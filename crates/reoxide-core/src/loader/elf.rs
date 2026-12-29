use crate::error::{Error, Result};
use crate::loader::{
    read_cstr_from_table, Arch, BinaryFormat, BinaryImage, Endianness, Relocation, Section,
    Symbol, SymbolKind,
};
use std::collections::HashMap;

const ET_REL: u16 = 1;
const EM_X86_64: u16 = 62;
const EM_AARCH64: u16 = 183;
const EM_RISCV: u16 = 243;

const SHT_SYMTAB: u32 = 2;
const SHT_RELA: u32 = 4;
const SHT_NOBITS: u32 = 8;
const SHT_DYNSYM: u32 = 11;

const SHF_WRITE: u64 = 0x1;
const SHF_ALLOC: u64 = 0x2;
const SHF_EXECINSTR: u64 = 0x4;

struct Reader<'a> {
    data: &'a [u8],
    endian: Endianness,
}

impl<'a> Reader<'a> {
    fn u16(&self, off: usize) -> Result<u16> {
        if off.checked_add(2).is_none_or(|end| end > self.data.len()) {
            return Err(Error::OutOfBounds {
                offset: off,
                len: self.data.len(),
            });
        }
        let b = [self.data[off], self.data[off + 1]];
        Ok(match self.endian {
            Endianness::Little => u16::from_le_bytes(b),
            Endianness::Big => u16::from_be_bytes(b),
        })
    }

    fn u32(&self, off: usize) -> Result<u32> {
        if off.checked_add(4).is_none_or(|end| end > self.data.len()) {
            return Err(Error::OutOfBounds {
                offset: off,
                len: self.data.len(),
            });
        }
        let b = [
            self.data[off],
            self.data[off + 1],
            self.data[off + 2],
            self.data[off + 3],
        ];
        Ok(match self.endian {
            Endianness::Little => u32::from_le_bytes(b),
            Endianness::Big => u32::from_be_bytes(b),
        })
    }

    fn u64(&self, off: usize) -> Result<u64> {
        if off.checked_add(8).is_none_or(|end| end > self.data.len()) {
            return Err(Error::OutOfBounds {
                offset: off,
                len: self.data.len(),
            });
        }
        let b = [
            self.data[off],
            self.data[off + 1],
            self.data[off + 2],
            self.data[off + 3],
            self.data[off + 4],
            self.data[off + 5],
            self.data[off + 6],
            self.data[off + 7],
        ];
        Ok(match self.endian {
            Endianness::Little => u64::from_le_bytes(b),
            Endianness::Big => u64::from_be_bytes(b),
        })
    }

    fn i64(&self, off: usize) -> Result<i64> {
        Ok(self.u64(off)? as i64)
    }
}

#[derive(Clone)]
struct RawShdr {
    name_off: u32,
    sh_type: u32,
    flags: u64,
    addr: u64,
    offset: u64,
    size: u64,
    link: u32,
    info: u32,
    entsize: u64,
}

#[derive(Clone)]
struct RawSym {
    name: String,
    shndx: u16,
    value: u64,
}

pub fn parse_elf(bytes: &[u8]) -> Result<BinaryImage> {
    if bytes.len() < 52 || &bytes[0..4] != b"\x7fELF" {
        return Err(Error::InvalidFormat("not an ELF file".into()));
    }
    let class = bytes[4];
    let format = match class {
        1 => BinaryFormat::Elf32,
        2 => BinaryFormat::Elf64,
        _ => return Err(Error::InvalidFormat(format!("invalid ELF class: {class}"))),
    };
    let endian = match bytes[5] {
        1 => Endianness::Little,
        2 => Endianness::Big,
        d => return Err(Error::InvalidFormat(format!("invalid ELF endianness: {d}"))),
    };
    let r = Reader {
        data: bytes,
        endian,
    };

    let e_type = r.u16(16)?;
    let e_machine = r.u16(18)?;
    let arch = match e_machine {
        EM_X86_64 => Arch::X86_64,
        EM_AARCH64 => Arch::AArch64,
        EM_RISCV => Arch::RiscV64,
        m => {
            return Err(Error::UnsupportedArch(format!(
                "ELF machine {m} (supported: x86-64, AArch64, RISC-V)"
            )))
        }
    };

    let (entry_point, shoff, shentsize, shnum, shstrndx) = if format == BinaryFormat::Elf64 {
        if bytes.len() < 64 {
            return Err(Error::InvalidFormat("truncated ELF64 header".into()));
        }
        (
            r.u64(24)?,
            r.u64(40)? as usize,
            r.u16(58)? as usize,
            r.u16(60)? as usize,
            r.u16(62)? as usize,
        )
    } else {
        (
            r.u32(24)? as u64,
            r.u32(32)? as usize,
            r.u16(46)? as usize,
            r.u16(48)? as usize,
            r.u16(50)? as usize,
        )
    };

    let min_shentsize = if format == BinaryFormat::Elf64 { 64 } else { 40 };
    let max_shdrs = if shentsize >= min_shentsize {
        bytes.len().saturating_sub(shoff) / shentsize
    } else {
        0
    };
    let bounded_shnum = shnum.min(max_shdrs);
    let mut raw_shdrs = Vec::with_capacity(bounded_shnum);
    if shoff != 0 && bounded_shnum > 0 && shentsize >= min_shentsize {
        for i in 0..bounded_shnum {
            let Some(base) = i.checked_mul(shentsize).and_then(|o| shoff.checked_add(o)) else {
                break;
            };
            if base.checked_add(shentsize).is_none_or(|e| e > bytes.len()) {
                break;
            }
            let sh = if format == BinaryFormat::Elf64 {
                RawShdr {
                    name_off: r.u32(base)?,
                    sh_type: r.u32(base + 4)?,
                    flags: r.u64(base + 8)?,
                    addr: r.u64(base + 16)?,
                    offset: r.u64(base + 24)?,
                    size: r.u64(base + 32)?,
                    link: r.u32(base + 40)?,
                    info: r.u32(base + 44)?,
                    entsize: r.u64(base + 56)?,
                }
            } else {
                RawShdr {
                    name_off: r.u32(base)?,
                    sh_type: r.u32(base + 4)?,
                    flags: r.u32(base + 8)? as u64,
                    addr: r.u32(base + 12)? as u64,
                    offset: r.u32(base + 16)? as u64,
                    size: r.u32(base + 20)? as u64,
                    link: r.u32(base + 24)?,
                    info: r.u32(base + 28)?,
                    entsize: r.u32(base + 36)? as u64,
                }
            };
            raw_shdrs.push(sh);
        }
    }

    let shstrtab = raw_shdrs
        .get(shstrndx)
        .and_then(|s| slice_section(bytes, s))
        .unwrap_or(&[]);

    // Assign synthetic base addresses for relocatable (.o) files so every section has a unique VA.
    let is_relocatable = e_type == ET_REL;
    let mut synth_cursor: u64 = 0x10_0000;
    let mut section_vaddrs: Vec<u64> = Vec::with_capacity(raw_shdrs.len());
    let mut sections: Vec<Section> = Vec::with_capacity(raw_shdrs.len());

    for (idx, sh) in raw_shdrs.iter().enumerate() {
        let name = read_cstr_from_table(shstrtab, sh.name_off as usize);
        let is_alloc = (sh.flags & SHF_ALLOC) != 0;
        let is_nobits = sh.sh_type == SHT_NOBITS;

        let vaddr = if is_relocatable && is_alloc && sh.addr == 0 && sh.size > 0 {
            let assigned = synth_cursor;
            let step = (sh.size.saturating_add(0xFFF) & !0xFFF).max(0x1000);
            synth_cursor = synth_cursor.saturating_add(step);
            assigned
        } else {
            sh.addr
        };
        section_vaddrs.push(vaddr);

        let data = if is_nobits {
            Vec::new()
        } else {
            slice_section(bytes, sh).unwrap_or(&[]).to_vec()
        };

        sections.push(Section {
            index: idx,
            name,
            vaddr,
            size: sh.size,
            file_offset: sh.offset,
            data,
            readable: is_alloc,
            writable: (sh.flags & SHF_WRITE) != 0,
            executable: (sh.flags & SHF_EXECINSTR) != 0,
            is_nobits,
        });
    }

    // Parse symbol tables (.symtab and .dynsym).
    let mut raw_symtabs: HashMap<usize, Vec<RawSym>> = HashMap::new();
    let mut symbols: Vec<Symbol> = Vec::new();

    for (sh_idx, sh) in raw_shdrs.iter().enumerate() {
        if sh.sh_type != SHT_SYMTAB && sh.sh_type != SHT_DYNSYM {
            continue;
        }
        let strtab = raw_shdrs
            .get(sh.link as usize)
            .and_then(|s| slice_section(bytes, s))
            .unwrap_or(&[]);
        let min_sym_size = if format == BinaryFormat::Elf64 { 24 } else { 16 };
        let entsize = if sh.entsize > 0 {
            sh.entsize as usize
        } else {
            min_sym_size
        };
        if entsize < min_sym_size {
            continue;
        }
        let sh_off = sh.offset as usize;
        let avail = bytes.len().saturating_sub(sh_off);
        let count = (sh.size as usize).min(avail) / entsize;
        let mut table = Vec::with_capacity(count);
        for i in 0..count {
            let Some(base) = i.checked_mul(entsize).and_then(|o| sh_off.checked_add(o)) else {
                break;
            };
            if base.checked_add(entsize).is_none_or(|e| e > bytes.len()) {
                break;
            }
            let (st_name, st_info, st_shndx, st_value, st_size) = if format == BinaryFormat::Elf64
            {
                (
                    r.u32(base)?,
                    bytes[base + 4],
                    r.u16(base + 6)?,
                    r.u64(base + 8)?,
                    r.u64(base + 16)?,
                )
            } else {
                (
                    r.u32(base)?,
                    bytes[base + 12],
                    r.u16(base + 14)?,
                    r.u32(base + 4)? as u64,
                    r.u32(base + 8)? as u64,
                )
            };
            let raw_name = read_cstr_from_table(strtab, st_name as usize);
            let clean_name = raw_name.split('@').next().unwrap_or(&raw_name).to_string();
            table.push(RawSym {
                name: clean_name.clone(),
                shndx: st_shndx,
                value: st_value,
            });

            if clean_name.is_empty() {
                continue;
            }
            let st_type = st_info & 0xF;
            let is_undef = st_shndx == 0;
            let kind = match st_type {
                2 => {
                    if is_undef {
                        SymbolKind::Import
                    } else {
                        SymbolKind::Function
                    }
                }
                1 => SymbolKind::Object,
                3 => SymbolKind::Section,
                _ => {
                    if is_undef {
                        SymbolKind::Import
                    } else if (st_shndx as usize) < sections.len()
                        && sections[st_shndx as usize].executable
                        && st_value != 0
                    {
                        SymbolKind::Function
                    } else {
                        SymbolKind::Unknown
                    }
                }
            };

            let addr = if is_undef {
                0
            } else if is_relocatable && (st_shndx as usize) < section_vaddrs.len() {
                section_vaddrs[st_shndx as usize].wrapping_add(st_value)
            } else {
                st_value
            };

            symbols.push(Symbol {
                name: clean_name,
                addr,
                size: st_size,
                kind,
                is_external: is_undef,
                section_index: if !is_undef && (st_shndx as usize) < sections.len() {
                    Some(st_shndx as usize)
                } else {
                    None
                },
            });
        }
        raw_symtabs.insert(sh_idx, table);
    }

    // Parse SHT_RELA relocations (both GOT/PLT dynamic relocations and .o section relocations).
    let mut got_to_sym: HashMap<u64, String> = HashMap::new();
    let mut relocations: Vec<Relocation> = Vec::new();

    for sh in &raw_shdrs {
        if sh.sh_type != SHT_RELA {
            continue;
        }
        let Some(symtab) = raw_symtabs.get(&(sh.link as usize)) else {
            continue;
        };
        let target_sec_idx = sh.info as usize;
        let target_sec_base = if is_relocatable && target_sec_idx < section_vaddrs.len() {
            section_vaddrs[target_sec_idx]
        } else {
            0
        };
        let entsize = if sh.entsize > 0 {
            sh.entsize as usize
        } else if format == BinaryFormat::Elf64 {
            24
        } else {
            12
        };
        let count = (sh.size as usize) / entsize;

        for i in 0..count {
            let base = sh.offset as usize + i * entsize;
            if base + entsize > bytes.len() {
                break;
            }
            let (r_offset, r_sym_idx, r_type, r_addend) = if format == BinaryFormat::Elf64 {
                let off = r.u64(base)?;
                let info = r.u64(base + 8)?;
                let addend = r.i64(base + 16)?;
                (off, (info >> 32) as usize, (info & 0xFFFF_FFFF) as u32, addend)
            } else {
                let off = r.u32(base)? as u64;
                let info = r.u32(base + 4)?;
                let addend = r.u32(base + 8)? as i32 as i64;
                (off, (info >> 8) as usize, info & 0xFF, addend)
            };

            let Some(sym) = symtab.get(r_sym_idx) else {
                continue;
            };
            let rel_vaddr = if is_relocatable {
                target_sec_base.wrapping_add(r_offset)
            } else {
                r_offset
            };

            // Determine symbol name & resolved target address (for section-relative rodata relocs).
            let mut sym_name = sym.name.clone();
            let target_addr = if sym.shndx != 0 && (sym.shndx as usize) < section_vaddrs.len() {
                let sec_base = if is_relocatable {
                    section_vaddrs[sym.shndx as usize]
                } else {
                    0
                };
                if sym_name.is_empty() {
                    sym_name = sections[sym.shndx as usize].name.clone();
                }
                Some((sec_base.wrapping_add(sym.value) as i64).wrapping_add(r_addend) as u64)
            } else {
                None
            };

            // Patch RV64 relocatable data/rodata jump-table entries (`R_RISCV_ADD32`=35, `SUB32`=39, `ADD64`=36, `SUB64`=40).
            if is_relocatable && arch == Arch::RiscV64 && target_sec_idx < sections.len()
                && let Some(ta) = target_addr {
                    let sec = &mut sections[target_sec_idx];
                    if !sec.executable && !sec.is_nobits {
                        let off = r_offset as usize;
                        match r_type {
                            35 | 39 if off + 4 <= sec.data.len() => {
                                let cur = u32::from_le_bytes([
                                    sec.data[off],
                                    sec.data[off + 1],
                                    sec.data[off + 2],
                                    sec.data[off + 3],
                                ]);
                                let next = if r_type == 35 {
                                    cur.wrapping_add(ta as u32)
                                } else {
                                    cur.wrapping_sub(ta as u32)
                                };
                                sec.data[off..off + 4].copy_from_slice(&next.to_le_bytes());
                            }
                            36 | 40 if off + 8 <= sec.data.len() => {
                                let cur = u64::from_le_bytes([
                                    sec.data[off],
                                    sec.data[off + 1],
                                    sec.data[off + 2],
                                    sec.data[off + 3],
                                    sec.data[off + 4],
                                    sec.data[off + 5],
                                    sec.data[off + 6],
                                    sec.data[off + 7],
                                ]);
                                let next = if r_type == 36 {
                                    cur.wrapping_add(ta)
                                } else {
                                    cur.wrapping_sub(ta)
                                };
                                sec.data[off..off + 8].copy_from_slice(&next.to_le_bytes());
                            }
                            _ => {}
                        }
                    }
                }

            if !sym_name.is_empty() {
                got_to_sym.insert(rel_vaddr, sym_name.clone());
                relocations.push(Relocation {
                    vaddr: rel_vaddr,
                    symbol_name: sym_name,
                    addend: r_addend,
                    target_addr,
                });
            }
        }
    }

    // Resolve PLT / .plt.sec stubs to imported symbols so calls to printf/malloc/etc. resolve cleanly!
    resolve_elf_plt_stubs(arch, &sections, &got_to_sym, &mut symbols);

    let image_base = sections
        .iter()
        .filter(|s| s.readable && s.vaddr > 0)
        .map(|s| s.vaddr)
        .min()
        .unwrap_or(0);

    let mut img = BinaryImage::new(
        format,
        arch,
        endian,
        entry_point,
        image_base,
        false,
        sections,
        symbols,
        relocations,
    );
    if arch == Arch::AArch64 {
        let (has_pac, has_bti) = detect_elf_aarch64_pac_bti(&img.sections);
        if has_pac || has_bti {
            img.has_pac = has_pac;
            img.arch_variant = Some(match (has_pac, has_bti) {
                (true, true) => "AArch64 (PAC+BTI)".into(),
                (true, false) => "AArch64 (PAC)".into(),
                (false, true) => "AArch64 (BTI)".into(),
                (false, false) => unreachable!(),
            });
        }
    }
    Ok(img)
}

fn detect_elf_aarch64_pac_bti(sections: &[Section]) -> (bool, bool) {
    let mut has_pac = false;
    let mut has_bti = false;
    for sec in sections {
        if sec.name != ".note.gnu.property" || sec.data.len() < 16 {
            continue;
        }
        let d = &sec.data;
        let namesz = u32::from_le_bytes([d[0], d[1], d[2], d[3]]) as usize;
        let descsz = u32::from_le_bytes([d[4], d[5], d[6], d[7]]) as usize;
        let ntype = u32::from_le_bytes([d[8], d[9], d[10], d[11]]);
        if ntype != 5 {
            continue;
        }
        let desc_off = 12 + ((namesz + 3) & !3);
        let desc_end = desc_off.saturating_add(descsz).min(d.len());
        let mut p = desc_off;
        while p + 8 <= desc_end {
            let pr_type = u32::from_le_bytes([d[p], d[p + 1], d[p + 2], d[p + 3]]);
            let pr_sz = u32::from_le_bytes([d[p + 4], d[p + 5], d[p + 6], d[p + 7]]) as usize;
            if pr_type == 0xC000_0000 && pr_sz >= 4 && p + 12 <= desc_end {
                let feat = u32::from_le_bytes([d[p + 8], d[p + 9], d[p + 10], d[p + 11]]);
                if (feat & 0x1) != 0 {
                    has_bti = true;
                }
                if (feat & 0x2) != 0 {
                    has_pac = true;
                }
            }
            p += 8 + ((pr_sz + 7) & !7);
        }
    }
    (has_pac, has_bti)
}

fn slice_section<'a>(bytes: &'a [u8], sh: &RawShdr) -> Option<&'a [u8]> {
    let start = sh.offset as usize;
    let end = start.checked_add(sh.size as usize)?;
    if end <= bytes.len() {
        Some(&bytes[start..end])
    } else {
        None
    }
}

fn resolve_elf_plt_stubs(
    arch: Arch,
    sections: &[Section],
    got_to_sym: &HashMap<u64, String>,
    symbols: &mut Vec<Symbol>,
) {
    if got_to_sym.is_empty() {
        return;
    }
    for sec in sections {
        if !sec.executable || (!sec.name.starts_with(".plt")) {
            continue;
        }
        let data = &sec.data;
        match arch {
            Arch::X86_64 => {
                // Scan 16-byte aligned (and unaligned fallback) PLT stubs for `ff 25 <disp32>` (jmp [rip+disp32]).
                let mut i = 0;
                while i + 6 <= data.len() {
                    let stub_start = i;
                    let mut pos = i;
                    // Optional endbr64 (f3 0f 1e fa)
                    if pos + 4 <= data.len() && &data[pos..pos + 4] == b"\xf3\x0f\x1e\xfa" {
                        pos += 4;
                    }
                    // Optional bnd prefix (f2)
                    if pos < data.len() && data[pos] == 0xf2 {
                        pos += 1;
                    }
                    if pos + 6 <= data.len() && data[pos] == 0xff && data[pos + 1] == 0x25 {
                        let disp = i32::from_le_bytes([
                            data[pos + 2],
                            data[pos + 3],
                            data[pos + 4],
                            data[pos + 5],
                        ]);
                        let next_rip = sec.vaddr + (pos as u64) + 6;
                        let got_addr = (next_rip as i64).wrapping_add(disp as i64) as u64;
                        if let Some(name) = got_to_sym.get(&got_addr) {
                            let stub_va = sec.vaddr + stub_start as u64;
                            symbols.push(Symbol {
                                name: name.clone(),
                                addr: stub_va,
                                size: 16,
                                kind: SymbolKind::Import,
                                is_external: true,
                                section_index: Some(sec.index),
                            });
                            i = (stub_start + 16).min(data.len());
                            continue;
                        }
                    }
                    i += 1;
                }
            }
            Arch::AArch64 => {
                // AArch64 PLT stub: ADRP x16, page; LDR x17, [x16, #off]; ADD x16, x16, #off; BR x17
                let mut i = 0;
                while i + 12 <= data.len() {
                    let w0 = u32::from_le_bytes([data[i], data[i + 1], data[i + 2], data[i + 3]]);
                    let w1 =
                        u32::from_le_bytes([data[i + 4], data[i + 5], data[i + 6], data[i + 7]]);
                    // ADRP: op=1 (bit31), bits[28:24]=10000
                    if (w0 & 0x9F00_0000) == 0x9000_0000 && (w1 & 0xFFC0_0000) == 0xF940_0000 {
                        let immlo = ((w0 >> 29) & 0x3) as i64;
                        let immhi = ((w0 >> 5) & 0x7FFFF) as i64;
                        let mut imm = (immhi << 2) | immlo;
                        if (imm & (1 << 20)) != 0 {
                            imm |= !((1i64 << 21) - 1);
                        }
                        let pc = sec.vaddr + i as u64;
                        let page = ((pc & !0xFFF) as i64).wrapping_add(imm << 12) as u64;
                        let ldr_off = (((w1 >> 10) & 0xFFF) as u64) * 8;
                        let got_addr = page.wrapping_add(ldr_off);
                        if let Some(name) = got_to_sym.get(&got_addr) {
                            symbols.push(Symbol {
                                name: name.clone(),
                                addr: pc,
                                size: 16,
                                kind: SymbolKind::Import,
                                is_external: true,
                                section_index: Some(sec.index),
                            });
                            i += 16;
                            continue;
                        }
                    }
                    i += 4;
                }
            }
            Arch::RiscV64 => {
                // RISC-V PLT stub: auipc t3, hi; ld t3, lo(t3); jalr t1, t3
                let mut i = 0;
                while i + 8 <= data.len() {
                    let w0 = u32::from_le_bytes([data[i], data[i + 1], data[i + 2], data[i + 3]]);
                    let w1 =
                        u32::from_le_bytes([data[i + 4], data[i + 5], data[i + 6], data[i + 7]]);
                    if (w0 & 0x7F) == 0x17 && (w1 & 0x7F) == 0x03 {
                        let pc = sec.vaddr + i as u64;
                        let hi = (w0 & 0xFFFF_F000) as i32 as i64;
                        let lo = ((w1 as i32) >> 20) as i64;
                        let got_addr = (pc as i64).wrapping_add(hi).wrapping_add(lo) as u64;
                        if let Some(name) = got_to_sym.get(&got_addr) {
                            symbols.push(Symbol {
                                name: name.clone(),
                                addr: pc,
                                size: 16,
                                kind: SymbolKind::Import,
                                is_external: true,
                                section_index: Some(sec.index),
                            });
                            i += 16;
                            continue;
                        }
                    }
                    i += 4;
                }
            }
        }
    }
}
