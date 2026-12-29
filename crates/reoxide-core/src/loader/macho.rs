use crate::error::{Error, Result};
use crate::loader::{
    read_cstr_from_table, read_u32_le, read_u64_le, Arch, BinaryFormat, BinaryImage, Endianness,
    Relocation, Section, Symbol, SymbolKind,
};

const MH_MAGIC_64: u32 = 0xFEED_FACF;
const FAT_MAGIC: u32 = 0xCAFE_BABE;

const CPU_TYPE_X86_64: u32 = 0x0100_0007;
const CPU_TYPE_ARM64: u32 = 0x0100_000C;
const CPU_SUBTYPE_ARM64E: u32 = 2;
const CPU_SUBTYPE_MASK: u32 = 0x00FF_FFFF;

const ARM64_RELOC_ADDEND: u32 = 10;

const MH_OBJECT: u32 = 1;
const LC_SYMTAB: u32 = 0x02;
const LC_SEGMENT_64: u32 = 0x19;
const LC_MAIN: u32 = 0x8000_0028;

const S_ATTR_PURE_INSTRUCTIONS: u32 = 0x8000_0000;
const S_ATTR_SOME_INSTRUCTIONS: u32 = 0x0000_0400;

pub fn parse_macho(bytes: &[u8]) -> Result<BinaryImage> {
    if bytes.len() < 32 {
        return Err(Error::InvalidFormat("truncated Mach-O header".into()));
    }
    let magic_be = u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
    if magic_be == FAT_MAGIC {
        return parse_fat_macho(bytes);
    }
    let magic_le = read_u32_le(bytes, 0)?;
    if magic_le != MH_MAGIC_64 {
        return Err(Error::InvalidFormat(format!(
            "unsupported Mach-O magic: {magic_le:#010x} (64-bit little-endian supported)"
        )));
    }

    let cputype = read_u32_le(bytes, 4)?;
    let cpusubtype = read_u32_le(bytes, 8)?;
    let arch = match cputype {
        CPU_TYPE_X86_64 => Arch::X86_64,
        CPU_TYPE_ARM64 => Arch::AArch64,
        c => {
            return Err(Error::UnsupportedArch(format!(
                "Mach-O cputype {c:#x} (supported: x86-64, ARM64)"
            )))
        }
    };
    let is_arm64e = cputype == CPU_TYPE_ARM64 && (cpusubtype & CPU_SUBTYPE_MASK) == CPU_SUBTYPE_ARM64E;
    let filetype = read_u32_le(bytes, 12)?;
    let ncmds = read_u32_le(bytes, 16)? as usize;

    let mut sections: Vec<Section> = Vec::new();
    let mut section_reloc_specs: Vec<(usize, usize, u64)> = Vec::new();
    let mut symtab_cmd: Option<(usize, usize, usize, usize)> = None;
    let mut entry_offset: u64 = 0;

    let is_object = filetype == MH_OBJECT;
    let mut cmd_off = 32usize;

    for _ in 0..ncmds {
        if cmd_off.checked_add(8).is_none_or(|e| e > bytes.len()) {
            break;
        }
        let cmd = read_u32_le(bytes, cmd_off)?;
        let cmdsize = read_u32_le(bytes, cmd_off + 4)? as usize;
        let Some(cmd_end) = cmd_off.checked_add(cmdsize) else {
            break;
        };
        if cmdsize < 8 || cmd_end > bytes.len() {
            break;
        }
        match cmd {
            LC_SEGMENT_64 => {
                if cmdsize >= 72 {
                    let initprot = read_u32_le(bytes, cmd_off + 60)?;
                    let nsects = read_u32_le(bytes, cmd_off + 64)? as usize;
                    let mut sect_off = cmd_off + 72;
                    for _ in 0..nsects {
                        if sect_off.checked_add(80).is_none_or(|e| e > cmd_end) {
                            break;
                        }
                        let sectname = read_fixed_cstr(&bytes[sect_off..sect_off + 16]);
                        let segname = read_fixed_cstr(&bytes[sect_off + 16..sect_off + 32]);
                        let addr = read_u64_le(bytes, sect_off + 32)?;
                        let size = read_u64_le(bytes, sect_off + 40)?;
                        let offset = read_u32_le(bytes, sect_off + 48)? as usize;
                        let reloff = read_u32_le(bytes, sect_off + 56)? as usize;
                        let nreloc = read_u32_le(bytes, sect_off + 60)? as usize;
                        let flags = read_u32_le(bytes, sect_off + 64)?;

                        let is_exec = if is_object {
                            (flags & (S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS)) != 0
                                || sectname == "__text"
                        } else {
                            (flags & (S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS)) != 0
                                || (initprot & 4) != 0
                                || sectname == "__text"
                        };
                        let is_write = if is_object {
                            segname == "__DATA" || segname == "__DATA_DIRTY"
                        } else {
                            (initprot & 2) != 0 || segname == "__DATA" || segname == "__DATA_DIRTY"
                        };
                        let is_nobits = (flags & 0xFF) == 1; // S_ZEROFILL

                        let data = if !is_nobits && offset > 0 && offset < bytes.len() {
                            let end = offset.saturating_add(size as usize).min(bytes.len());
                            bytes[offset..end].to_vec()
                        } else {
                            Vec::new()
                        };

                        let full_name = if segname.is_empty() {
                            sectname
                        } else {
                            format!("{segname},{sectname}")
                        };
                        let idx = sections.len();
                        let vaddr = if is_object {
                            0x10_0000u64.wrapping_add(addr)
                        } else {
                            addr
                        };
                        if reloff > 0 && nreloc > 0 {
                            section_reloc_specs.push((reloff, nreloc, vaddr));
                        }
                        sections.push(Section {
                            index: idx,
                            name: full_name,
                            vaddr,
                            size,
                            file_offset: offset as u64,
                            data,
                            readable: true,
                            writable: is_write,
                            executable: is_exec,
                            is_nobits,
                        });
                        sect_off += 80;
                    }
                }
            }
            LC_SYMTAB => {
                if cmdsize >= 24 {
                    let symoff = read_u32_le(bytes, cmd_off + 8)? as usize;
                    let nsyms = read_u32_le(bytes, cmd_off + 12)? as usize;
                    let stroff = read_u32_le(bytes, cmd_off + 16)? as usize;
                    let strsize = read_u32_le(bytes, cmd_off + 20)? as usize;
                    symtab_cmd = Some((symoff, nsyms, stroff, strsize));
                }
            }
            LC_MAIN
                if cmdsize >= 16 => {
                    entry_offset = read_u64_le(bytes, cmd_off + 8)?;
                }
            _ => {}
        }
        cmd_off = cmd_end;
    }

    let mut symbols: Vec<Symbol> = Vec::new();
    let mut raw_sym_list: Vec<(String, u64)> = Vec::new();

    if let Some((symoff, nsyms, stroff, strsize)) = symtab_cmd {
        let strtab = if let Some(str_end) = stroff.checked_add(strsize)
            && str_end <= bytes.len()
        {
            &bytes[stroff..str_end]
        } else if stroff < bytes.len() {
            &bytes[stroff..]
        } else {
            &[]
        };
        for i in 0..nsyms {
            let Some(base) = i.checked_mul(16).and_then(|o| symoff.checked_add(o)) else {
                break;
            };
            if base.checked_add(16).is_none_or(|e| e > bytes.len()) {
                break;
            }
            let n_strx = read_u32_le(bytes, base)? as usize;
            let n_type = bytes[base + 4];
            let n_sect = bytes[base + 5] as usize;
            let n_value = read_u64_le(bytes, base + 8)?;

            let raw_name = read_cstr_from_table(strtab, n_strx);
            let clean_name = raw_name
                .strip_prefix('_')
                .unwrap_or(&raw_name)
                .to_string();

            let is_stab = (n_type & 0xE0) != 0;
            let sym_type = n_type & 0x0E;
            let is_undef = sym_type == 0x00;

            let addr = if is_undef {
                0
            } else if is_object {
                0x10_0000u64.wrapping_add(n_value)
            } else {
                n_value
            };
            raw_sym_list.push((clean_name.clone(), addr));

            if is_stab || clean_name.is_empty() {
                continue;
            }

            let sec_idx = if n_sect > 0 && n_sect <= sections.len() {
                Some(n_sect - 1)
            } else {
                None
            };
            let is_local_label = clean_name.starts_with("ltmp")
                || clean_name.starts_with("l_")
                || clean_name.starts_with("LBB");
            let kind = if is_undef {
                SymbolKind::Import
            } else if is_local_label {
                SymbolKind::Unknown
            } else if sec_idx.map(|s| sections[s].executable).unwrap_or(false) {
                SymbolKind::Function
            } else {
                SymbolKind::Object
            };

            symbols.push(Symbol {
                name: clean_name,
                addr,
                size: 0,
                kind,
                is_external: is_undef,
                section_index: sec_idx,
            });
        }
    }

    let mut relocations = Vec::new();
    for (reloff, nreloc, sec_va) in section_reloc_specs {
        let mut pending_addend: Option<(u32, i64)> = None;
        for i in 0..nreloc {
            let base = reloff + i * 8;
            if base + 8 > bytes.len() {
                break;
            }
            let r_addr = read_u32_le(bytes, base)?;
            let r_word = read_u32_le(bytes, base + 4)?;
            let r_symbolnum = (r_word & 0x00FF_FFFF) as usize;
            let r_extern = ((r_word >> 27) & 1) != 0;
            let r_type = (r_word >> 28) & 0xF;

            // ARM64_RELOC_ADDEND encodes a signed 24-bit addend for the following relocation at the same r_addr.
            if arch == Arch::AArch64 && r_type == ARM64_RELOC_ADDEND {
                let raw24 = (r_word & 0x00FF_FFFF) as i32;
                let signed24 = ((raw24 << 8) >> 8) as i64;
                pending_addend = Some((r_addr, signed24));
                continue;
            }

            let addend = match pending_addend.take() {
                Some((pa_addr, val)) if pa_addr == r_addr => val,
                _ => 0,
            };

            if r_extern {
                if let Some((sym_name, target_addr)) = raw_sym_list.get(r_symbolnum) {
                    let resolved = if *target_addr != 0 {
                        Some((*target_addr as i64).wrapping_add(addend) as u64)
                    } else {
                        None
                    };
                    relocations.push(Relocation {
                        vaddr: sec_va.wrapping_add(r_addr as u64),
                        symbol_name: sym_name.clone(),
                        addend,
                        target_addr: resolved,
                    });
                }
            } else if r_symbolnum > 0 && r_symbolnum <= sections.len() {
                let sec = &sections[r_symbolnum - 1];
                relocations.push(Relocation {
                    vaddr: sec_va.wrapping_add(r_addr as u64),
                    symbol_name: sec.name.clone(),
                    addend,
                    target_addr: Some((sec.vaddr as i64).wrapping_add(addend) as u64),
                });
            }
        }
    }

    let image_base = sections
        .iter()
        .map(|s| s.vaddr)
        .filter(|&a| a > 0)
        .min()
        .unwrap_or(0);
    let entry_point = if entry_offset != 0 {
        image_base.wrapping_add(entry_offset)
    } else {
        0
    };

    let mut img = BinaryImage::new(
        BinaryFormat::MachO64,
        arch,
        Endianness::Little,
        entry_point,
        image_base,
        false,
        sections,
        symbols,
        relocations,
    );
    if is_arm64e {
        img.has_pac = true;
        img.arch_variant = Some("arm64e (PAC)".into());
    }
    Ok(img)
}

fn parse_fat_macho(bytes: &[u8]) -> Result<BinaryImage> {
    if bytes.len() < 8 {
        return Err(Error::InvalidFormat("truncated fat Mach-O header".into()));
    }
    let nfat = u32::from_be_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]) as usize;
    let mut chosen: Option<(usize, usize)> = None;
    for i in 0..nfat {
        let Some(base) = i.checked_mul(20).and_then(|o| 8usize.checked_add(o)) else {
            break;
        };
        if base.checked_add(20).is_none_or(|e| e > bytes.len()) {
            break;
        }
        let cputype = u32::from_be_bytes([
            bytes[base],
            bytes[base + 1],
            bytes[base + 2],
            bytes[base + 3],
        ]);
        let offset = u32::from_be_bytes([
            bytes[base + 8],
            bytes[base + 9],
            bytes[base + 10],
            bytes[base + 11],
        ]) as usize;
        let size = u32::from_be_bytes([
            bytes[base + 12],
            bytes[base + 13],
            bytes[base + 14],
            bytes[base + 15],
        ]) as usize;
        // Require `offset > 0` so a malformed fat slice pointing to offset 0 cannot infinitely recurse.
        if matches!(cputype, CPU_TYPE_ARM64 | CPU_TYPE_X86_64)
            && offset > 0
            && offset.checked_add(size).is_some_and(|end| end <= bytes.len())
        {
            chosen = Some((offset, size));
            if cputype == CPU_TYPE_ARM64 {
                break;
            }
        }
    }
    let (off, sz) = chosen.ok_or_else(|| {
        Error::UnsupportedArch("no supported 64-bit slice (ARM64/x86-64) in fat Mach-O".into())
    })?;
    parse_macho(&bytes[off..off + sz])
}

fn read_fixed_cstr(slice: &[u8]) -> String {
    let end = slice.iter().position(|&b| b == 0).unwrap_or(slice.len());
    String::from_utf8_lossy(&slice[..end]).into_owned()
}
