use crate::error::{Error, Result};
use crate::loader::{
    read_cstr_from_table, read_u16_le, read_u32_le, read_u64_le, Arch, BinaryFormat, BinaryImage,
    Endianness, Relocation, Section, Symbol, SymbolKind,
};
use std::collections::HashMap;

const IMAGE_FILE_MACHINE_AMD64: u16 = 0x8664;
const IMAGE_FILE_MACHINE_ARM64: u16 = 0xAA64;
const IMAGE_FILE_MACHINE_RISCV64: u16 = 0x5064;

const IMAGE_SCN_CNT_UNINITIALIZED_DATA: u32 = 0x0000_0080;
const IMAGE_SCN_MEM_EXECUTE: u32 = 0x2000_0000;
const IMAGE_SCN_MEM_READ: u32 = 0x4000_0000;
const IMAGE_SCN_MEM_WRITE: u32 = 0x8000_0000;

fn map_machine(machine: u16) -> Result<Arch> {
    match machine {
        IMAGE_FILE_MACHINE_AMD64 => Ok(Arch::X86_64),
        IMAGE_FILE_MACHINE_ARM64 => Ok(Arch::AArch64),
        IMAGE_FILE_MACHINE_RISCV64 => Ok(Arch::RiscV64),
        m => Err(Error::UnsupportedArch(format!(
            "PE/COFF machine {m:#06x} (supported: AMD64, ARM64, RISCV64)"
        ))),
    }
}

pub fn parse_pe(bytes: &[u8]) -> Result<BinaryImage> {
    if bytes.len() < 0x40 || &bytes[0..2] != b"MZ" {
        return Err(Error::InvalidFormat("not a PE file".into()));
    }
    let pe_off = read_u32_le(bytes, 0x3C)? as usize;
    if pe_off.checked_add(24).is_none_or(|e| e > bytes.len())
        || &bytes[pe_off..pe_off + 4] != b"PE\0\0"
    {
        return Err(Error::InvalidFormat("missing PE signature".into()));
    }

    let coff_off = pe_off + 4;
    let machine = read_u16_le(bytes, coff_off)?;
    let arch = map_machine(machine)?;
    let num_sections = read_u16_le(bytes, coff_off + 2)? as usize;
    let opt_hdr_size = read_u16_le(bytes, coff_off + 16)? as usize;

    let opt_off = coff_off + 20;
    if opt_off
        .checked_add(opt_hdr_size)
        .is_none_or(|e| e > bytes.len())
        || opt_hdr_size < 24
    {
        return Err(Error::InvalidFormat("truncated PE optional header".into()));
    }

    let opt_magic = read_u16_le(bytes, opt_off)?;
    let (format, entry_rva, image_base, num_rva_and_sizes, dd_off) = match opt_magic {
        0x010B => (
            BinaryFormat::Pe32,
            read_u32_le(bytes, opt_off + 16)? as u64,
            read_u32_le(bytes, opt_off + 28)? as u64,
            read_u32_le(bytes, opt_off + 92)? as usize,
            opt_off + 96,
        ),
        0x020B => (
            BinaryFormat::Pe64,
            read_u32_le(bytes, opt_off + 16)? as u64,
            read_u64_le(bytes, opt_off + 24)?,
            read_u32_le(bytes, opt_off + 108)? as usize,
            opt_off + 112,
        ),
        m => {
            return Err(Error::InvalidFormat(format!(
                "invalid PE optional header magic: {m:#x}"
            )))
        }
    };

    let sec_table_off = opt_off + opt_hdr_size;
    let max_secs = bytes.len().saturating_sub(sec_table_off) / 40;
    let mut sections = Vec::with_capacity(num_sections.min(max_secs));
    for i in 0..num_sections {
        let Some(base) = i.checked_mul(40).and_then(|o| sec_table_off.checked_add(o)) else {
            break;
        };
        if base.checked_add(40).is_none_or(|e| e > bytes.len()) {
            break;
        }
        let name_bytes = &bytes[base..base + 8];
        let name_end = name_bytes.iter().position(|&b| b == 0).unwrap_or(8);
        let name = String::from_utf8_lossy(&name_bytes[..name_end]).into_owned();
        let virtual_size = read_u32_le(bytes, base + 8)? as u64;
        let virtual_addr = read_u32_le(bytes, base + 12)? as u64;
        let raw_size = read_u32_le(bytes, base + 16)? as usize;
        let raw_ptr = read_u32_le(bytes, base + 20)? as usize;
        let chars = read_u32_le(bytes, base + 36)?;

        let data = if raw_ptr > 0 && raw_size > 0 && raw_ptr < bytes.len() {
            let end = raw_ptr.saturating_add(raw_size).min(bytes.len());
            bytes[raw_ptr..end].to_vec()
        } else {
            Vec::new()
        };

        let size = virtual_size.max(data.len() as u64);
        sections.push(Section {
            index: i,
            name,
            vaddr: image_base.wrapping_add(virtual_addr),
            size,
            file_offset: raw_ptr as u64,
            data,
            readable: (chars & IMAGE_SCN_MEM_READ) != 0,
            writable: (chars & IMAGE_SCN_MEM_WRITE) != 0,
            executable: (chars & IMAGE_SCN_MEM_EXECUTE) != 0,
            is_nobits: (chars & IMAGE_SCN_CNT_UNINITIALIZED_DATA) != 0 && raw_size == 0,
        });
    }

    let rva_to_offset = |rva: u64| -> Option<usize> {
        let va = image_base.wrapping_add(rva);
        for sec in &sections {
            if va >= sec.vaddr && va < sec.vaddr + sec.size {
                let delta = (va - sec.vaddr) as usize;
                let file_off = (sec.file_offset as usize).checked_add(delta)?;
                if file_off < bytes.len() {
                    return Some(file_off);
                }
            }
        }
        None
    };

    let mut symbols: Vec<Symbol> = Vec::new();
    let entry_point = image_base.wrapping_add(entry_rva);
    if entry_rva != 0 {
        symbols.push(Symbol {
            name: "entry_point".into(),
            addr: entry_point,
            size: 0,
            kind: SymbolKind::Function,
            is_external: false,
            section_index: None,
        });
    }

    // Export Directory (index 0)
    if num_rva_and_sizes > 0 && dd_off + 8 <= bytes.len() {
        let exp_rva = read_u32_le(bytes, dd_off)? as u64;
        let exp_size = read_u32_le(bytes, dd_off + 4)? as u64;
        if exp_rva != 0 && exp_size != 0
            && let Some(exp_off) = rva_to_offset(exp_rva)
                && exp_off + 40 <= bytes.len() {
                    let num_names = read_u32_le(bytes, exp_off + 24)? as usize;
                    let funcs_rva = read_u32_le(bytes, exp_off + 28)? as u64;
                    let names_rva = read_u32_le(bytes, exp_off + 32)? as u64;
                    let ords_rva = read_u32_le(bytes, exp_off + 36)? as u64;
                    if let (Some(funcs_off), Some(names_off), Some(ords_off)) = (
                        rva_to_offset(funcs_rva),
                        rva_to_offset(names_rva),
                        rva_to_offset(ords_rva),
                    ) {
                        for i in 0..num_names.min(65536) {
                            let Some(name_rva) = read_u32_le(bytes, names_off + i * 4).ok() else {
                                break;
                            };
                            let Some(ord) = read_u16_le(bytes, ords_off + i * 2).ok() else {
                                break;
                            };
                            let Some(fn_rva) =
                                read_u32_le(bytes, funcs_off + (ord as usize) * 4).ok()
                            else {
                                continue;
                            };
                            if let Some(name_off) = rva_to_offset(name_rva as u64) {
                                let name = read_cstr_from_table(bytes, name_off);
                                if !name.is_empty() {
                                    symbols.push(Symbol {
                                        name,
                                        addr: image_base.wrapping_add(fn_rva as u64),
                                        size: 0,
                                        kind: SymbolKind::Function,
                                        is_external: false,
                                        section_index: None,
                                    });
                                }
                            }
                        }
                    }
                }
    }

    // Import Directory (index 1)
    let mut iat_to_sym: HashMap<u64, String> = HashMap::new();
    if num_rva_and_sizes > 1 && dd_off + 16 <= bytes.len() {
        let imp_rva = read_u32_le(bytes, dd_off + 8)? as u64;
        if imp_rva != 0
            && let Some(mut desc_off) = rva_to_offset(imp_rva) {
                while desc_off + 20 <= bytes.len() {
                    let orig_first_thunk = read_u32_le(bytes, desc_off)? as u64;
                    let name_rva = read_u32_le(bytes, desc_off + 12)? as u64;
                    let first_thunk = read_u32_le(bytes, desc_off + 16)? as u64;
                    if orig_first_thunk == 0 && name_rva == 0 && first_thunk == 0 {
                        break;
                    }
                    let lookup_rva = if orig_first_thunk != 0 {
                        orig_first_thunk
                    } else {
                        first_thunk
                    };
                    if let Some(mut thunk_off) = rva_to_offset(lookup_rva) {
                        let stride = if format == BinaryFormat::Pe64 { 8 } else { 4 };
                        let mut idx = 0u64;
                        while thunk_off + stride <= bytes.len() {
                            let val = if stride == 8 {
                                read_u64_le(bytes, thunk_off)?
                            } else {
                                read_u32_le(bytes, thunk_off)? as u64
                            };
                            if val == 0 {
                                break;
                            }
                            let is_ordinal = if stride == 8 {
                                (val & (1u64 << 63)) != 0
                            } else {
                                (val & (1u64 << 31)) != 0
                            };
                            let iat_va = image_base
                                .wrapping_add(first_thunk)
                                .wrapping_add(idx * stride as u64);
                            if !is_ordinal
                                && let Some(hint_off) = rva_to_offset(val & 0x7FFF_FFFF) {
                                    let fn_name = read_cstr_from_table(bytes, hint_off + 2);
                                    if !fn_name.is_empty() {
                                        iat_to_sym.insert(iat_va, fn_name.clone());
                                        symbols.push(Symbol {
                                            name: fn_name,
                                            addr: iat_va,
                                            size: stride as u64,
                                            kind: SymbolKind::Import,
                                            is_external: true,
                                            section_index: None,
                                        });
                                    }
                                }
                            thunk_off += stride;
                            idx += 1;
                        }
                    }
                    desc_off += 20;
                }
            }
    }

    // Resolve x86-64 import jump thunks (`ff 25 <disp32>` -> IAT slot).
    if arch == Arch::X86_64 && !iat_to_sym.is_empty() {
        for sec in &sections {
            if !sec.executable {
                continue;
            }
            let d = &sec.data;
            let mut i = 0;
            while i + 6 <= d.len() {
                if d[i] == 0xFF && d[i + 1] == 0x25 {
                    let disp = i32::from_le_bytes([d[i + 2], d[i + 3], d[i + 4], d[i + 5]]);
                    let next_rip = sec.vaddr + i as u64 + 6;
                    let target = (next_rip as i64).wrapping_add(disp as i64) as u64;
                    if let Some(name) = iat_to_sym.get(&target) {
                        symbols.push(Symbol {
                            name: name.clone(),
                            addr: sec.vaddr + i as u64,
                            size: 6,
                            kind: SymbolKind::Import,
                            is_external: true,
                            section_index: Some(sec.index),
                        });
                        i += 6;
                        continue;
                    }
                }
                i += 1;
            }
        }
    }

    Ok(BinaryImage::new(
        format,
        arch,
        Endianness::Little,
        entry_point,
        image_base,
        true,
        sections,
        symbols,
        Vec::new(),
    ))
}

/// Parses a raw COFF `.obj` file (e.g., produced by `clang --target=x86_64-pc-windows-msvc -c`).
pub fn parse_coff(bytes: &[u8]) -> Result<BinaryImage> {
    if bytes.len() < 20 {
        return Err(Error::InvalidFormat("truncated COFF header".into()));
    }
    let machine = read_u16_le(bytes, 0)?;
    let arch = map_machine(machine)?;
    let num_sections = read_u16_le(bytes, 2)? as usize;
    let symtab_off = read_u32_le(bytes, 8)? as usize;
    let num_syms = read_u32_le(bytes, 12)? as usize;
    let opt_hdr_size = read_u16_le(bytes, 16)? as usize;

    let sec_off = 20 + opt_hdr_size;
    let mut synth_va: u64 = 0x10_0000;
    let mut sections = Vec::with_capacity(num_sections);
    let mut raw_reloc_info: Vec<(usize, usize, u64)> = Vec::new();

    for i in 0..num_sections {
        let base = sec_off + i * 40;
        if base + 40 > bytes.len() {
            break;
        }
        let name_bytes = &bytes[base..base + 8];
        let name_end = name_bytes.iter().position(|&b| b == 0).unwrap_or(8);
        let name = String::from_utf8_lossy(&name_bytes[..name_end]).into_owned();
        let raw_size = read_u32_le(bytes, base + 16)? as usize;
        let raw_ptr = read_u32_le(bytes, base + 20)? as usize;
        let reloc_ptr = read_u32_le(bytes, base + 24)? as usize;
        let num_relocs = read_u16_le(bytes, base + 32)? as usize;
        let chars = read_u32_le(bytes, base + 36)?;

        let data = if raw_ptr > 0 && raw_size > 0 && raw_ptr < bytes.len() {
            let end = raw_ptr.saturating_add(raw_size).min(bytes.len());
            bytes[raw_ptr..end].to_vec()
        } else {
            Vec::new()
        };

        let vaddr = synth_va;
        let step = ((raw_size as u64 + 0xFFF) & !0xFFF).max(0x1000);
        synth_va += step;

        if reloc_ptr > 0 && num_relocs > 0 {
            raw_reloc_info.push((reloc_ptr, num_relocs, vaddr));
        }

        sections.push(Section {
            index: i,
            name,
            vaddr,
            size: raw_size as u64,
            file_offset: raw_ptr as u64,
            data,
            readable: (chars & IMAGE_SCN_MEM_READ) != 0,
            writable: (chars & IMAGE_SCN_MEM_WRITE) != 0,
            executable: (chars & IMAGE_SCN_MEM_EXECUTE) != 0,
            is_nobits: (chars & IMAGE_SCN_CNT_UNINITIALIZED_DATA) != 0 && raw_size == 0,
        });
    }

    let strtab_off = num_syms
        .checked_mul(18)
        .and_then(|o| symtab_off.checked_add(o))
        .unwrap_or(bytes.len());
    let strtab = if strtab_off < bytes.len() {
        &bytes[strtab_off..]
    } else {
        &[]
    };

    let mut symbols = Vec::new();
    let mut coff_sym_names: HashMap<usize, (String, Option<u64>)> = HashMap::new();
    let mut idx = 0;
    while idx < num_syms {
        let Some(base) = idx.checked_mul(18).and_then(|o| symtab_off.checked_add(o)) else {
            break;
        };
        if base.checked_add(18).is_none_or(|e| e > bytes.len()) {
            break;
        }
        let zeroes = read_u32_le(bytes, base)?;
        let name = if zeroes == 0 {
            let str_off = read_u32_le(bytes, base + 4)? as usize;
            read_cstr_from_table(strtab, str_off)
        } else {
            let nb = &bytes[base..base + 8];
            let end = nb.iter().position(|&b| b == 0).unwrap_or(8);
            String::from_utf8_lossy(&nb[..end]).into_owned()
        };
        let value = read_u32_le(bytes, base + 8)? as u64;
        let sec_num = read_u16_le(bytes, base + 12)? as i16;
        let sym_type = read_u16_le(bytes, base + 14)?;
        let storage_class = bytes[base + 16];
        let num_aux = bytes[base + 17] as usize;

        let is_func = (sym_type & 0xF0) == 0x20
            || (sec_num > 0
                && ((sec_num - 1) as usize) < sections.len()
                && sections[(sec_num - 1) as usize].executable
                && (storage_class == 2 || storage_class == 3)
                && !name.starts_with('.'));

        let addr = if sec_num > 0 && ((sec_num - 1) as usize) < sections.len() {
            Some(sections[(sec_num - 1) as usize].vaddr.wrapping_add(value))
        } else {
            None
        };

        coff_sym_names.insert(idx, (name.clone(), addr));

        if !name.is_empty() && (storage_class == 2 || storage_class == 3) {
            let kind = if sec_num == 0 {
                SymbolKind::Import
            } else if is_func {
                SymbolKind::Function
            } else if name.starts_with('.') {
                SymbolKind::Section
            } else {
                SymbolKind::Object
            };
            symbols.push(Symbol {
                name,
                addr: addr.unwrap_or(0),
                size: 0,
                kind,
                is_external: sec_num == 0,
                section_index: if sec_num > 0 {
                    Some((sec_num - 1) as usize)
                } else {
                    None
                },
            });
        }

        idx += 1 + num_aux;
    }

    let mut relocations = Vec::new();
    for (rel_off, count, sec_va) in raw_reloc_info {
        for i in 0..count {
            let base = rel_off + i * 10;
            if base + 10 > bytes.len() {
                break;
            }
            let rva = read_u32_le(bytes, base)? as u64;
            let sym_idx = read_u32_le(bytes, base + 4)? as usize;
            if let Some((sym_name, target_addr)) = coff_sym_names.get(&sym_idx) {
                relocations.push(Relocation {
                    vaddr: sec_va.wrapping_add(rva),
                    symbol_name: sym_name.clone(),
                    addend: 0,
                    target_addr: *target_addr,
                });
            }
        }
    }

    Ok(BinaryImage::new(
        BinaryFormat::Coff,
        arch,
        Endianness::Little,
        0,
        0x10_0000,
        true,
        sections,
        symbols,
        relocations,
    ))
}
