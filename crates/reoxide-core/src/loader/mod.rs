pub mod elf;
pub mod macho;
pub mod pe;

use crate::error::{Error, Result};
use std::collections::HashMap;
use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinaryFormat {
    Elf32,
    Elf64,
    Pe32,
    Pe64,
    Coff,
    MachO64,
}

impl fmt::Display for BinaryFormat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BinaryFormat::Elf32 => write!(f, "ELF32"),
            BinaryFormat::Elf64 => write!(f, "ELF64"),
            BinaryFormat::Pe32 => write!(f, "PE32"),
            BinaryFormat::Pe64 => write!(f, "PE32+ (64-bit)"),
            BinaryFormat::Coff => write!(f, "COFF Object"),
            BinaryFormat::MachO64 => write!(f, "Mach-O 64-bit"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Arch {
    X86_64,
    AArch64,
    RiscV64,
}

impl fmt::Display for Arch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Arch::X86_64 => write!(f, "x86-64"),
            Arch::AArch64 => write!(f, "AArch64 (ARM64)"),
            Arch::RiscV64 => write!(f, "RISC-V 64"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Endianness {
    Little,
    Big,
}

#[derive(Debug, Clone)]
pub struct Section {
    pub index: usize,
    pub name: String,
    pub vaddr: u64,
    pub size: u64,
    pub file_offset: u64,
    pub data: Vec<u8>,
    pub readable: bool,
    pub writable: bool,
    pub executable: bool,
    pub is_nobits: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SymbolKind {
    Function,
    Object,
    Import,
    Section,
    Unknown,
}

#[derive(Debug, Clone)]
pub struct Symbol {
    pub name: String,
    pub addr: u64,
    pub size: u64,
    pub kind: SymbolKind,
    pub is_external: bool,
    pub section_index: Option<usize>,
}

#[derive(Debug, Clone)]
pub struct Relocation {
    pub vaddr: u64,
    pub symbol_name: String,
    pub addend: i64,
    pub target_addr: Option<u64>,
}

#[derive(Debug, Clone)]
pub struct FunctionSpan {
    pub name: String,
    pub addr: u64,
    pub size: u64,
}

#[derive(Debug, Clone)]
pub struct BinaryImage {
    pub format: BinaryFormat,
    pub arch: Arch,
    pub endian: Endianness,
    pub entry_point: u64,
    pub image_base: u64,
    pub is_windows_abi: bool,
    pub has_pac: bool,
    pub arch_variant: Option<String>,
    /// Detected source programming language (`C`, `C++`, `Rust`, or `Go`).
    pub source_language: crate::demangle::SourceLanguage,
    pub sections: Vec<Section>,
    pub symbols: Vec<Symbol>,
    pub relocations: Vec<Relocation>,
    symbol_by_addr: HashMap<u64, usize>,
    reloc_by_addr: HashMap<u64, usize>,
    relocs_by_vaddr: Vec<(u64, usize)>,
    /// Non-empty sections sorted by `(vaddr, end, section_idx)` for O(log S) lookup.
    sections_by_vaddr: Vec<(u64, u64, usize)>,
    sections_disjoint: bool,
}

impl BinaryImage {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        format: BinaryFormat,
        arch: Arch,
        endian: Endianness,
        entry_point: u64,
        image_base: u64,
        is_windows_abi: bool,
        sections: Vec<Section>,
        symbols: Vec<Symbol>,
        relocations: Vec<Relocation>,
    ) -> Self {
        let mut img = Self {
            format,
            arch,
            endian,
            entry_point,
            image_base,
            is_windows_abi,
            has_pac: false,
            arch_variant: None,
            source_language: crate::demangle::SourceLanguage::C,
            sections,
            symbols,
            relocations,
            symbol_by_addr: HashMap::new(),
            reloc_by_addr: HashMap::new(),
            relocs_by_vaddr: Vec::new(),
            sections_by_vaddr: Vec::new(),
            sections_disjoint: true,
        };
        img.rebuild_indices();
        img
    }

    pub fn rebuild_indices(&mut self) {
        self.source_language =
            crate::demangle::detect_source_language(&self.sections, &self.symbols);
        self.sections_by_vaddr.clear();
        for (idx, sec) in self.sections.iter().enumerate() {
            if sec.size > 0 {
                self.sections_by_vaddr
                    .push((sec.vaddr, sec.vaddr.saturating_add(sec.size), idx));
            }
        }
        self.sections_by_vaddr
            .sort_unstable_by_key(|&(va, _, idx)| (va, idx));
        self.sections_disjoint = self
            .sections_by_vaddr
            .windows(2)
            .all(|w| w[0].1 <= w[1].0);

        self.symbol_by_addr.clear();
        for (idx, sym) in self.symbols.iter().enumerate() {
            if sym.addr == 0 && sym.is_external {
                continue;
            }
            // Prefer Function/Import/Object over Section/Unknown if sharing an address.
            match self.symbol_by_addr.get(&sym.addr) {
                Some(&existing) => {
                    let prev_rank = symbol_priority(&self.symbols[existing]);
                    let curr_rank = symbol_priority(sym);
                    if curr_rank > prev_rank {
                        self.symbol_by_addr.insert(sym.addr, idx);
                    }
                }
                None => {
                    self.symbol_by_addr.insert(sym.addr, idx);
                }
            }
        }
        self.reloc_by_addr.clear();
        self.relocs_by_vaddr.clear();
        self.relocs_by_vaddr.reserve(self.relocations.len());
        for (idx, rel) in self.relocations.iter().enumerate() {
            self.reloc_by_addr.insert(rel.vaddr, idx);
            self.relocs_by_vaddr.push((rel.vaddr, idx));
        }
        self.relocs_by_vaddr.sort_unstable();
    }

    /// Auto-detect binary format and parse ELF, PE/COFF, or Mach-O.
    pub fn parse(bytes: &[u8]) -> Result<Self> {
        if bytes.len() < 4 {
            return Err(Error::InvalidFormat("file is smaller than 4 bytes".into()));
        }
        if &bytes[0..4] == b"\x7fELF" {
            return elf::parse_elf(bytes);
        }
        if &bytes[0..2] == b"MZ" {
            return pe::parse_pe(bytes);
        }
        let magic_be = u32::from_be_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
        let magic_le = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
        if matches!(
            magic_le,
            0xFEED_FACF | 0xCF_FA_ED_FE | 0xFEED_FACE | 0xCE_FA_ED_FE
        ) || matches!(magic_be, 0xCAFE_BABE | 0xCAFE_BABF)
        {
            return macho::parse_macho(bytes);
        }
        // Raw COFF object file detection (AMD64=0x8664, ARM64=0xAA64, RISCV64=0x5064).
        let machine = u16::from_le_bytes([bytes[0], bytes[1]]);
        if matches!(machine, 0x8664 | 0xAA64 | 0x5064) && bytes.len() >= 20 {
            return pe::parse_coff(bytes);
        }
        Err(Error::InvalidFormat(format!(
            "unrecognized magic bytes: {:02x} {:02x} {:02x} {:02x}",
            bytes[0], bytes[1], bytes[2], bytes[3]
        )))
    }

    pub fn section_containing(&self, vaddr: u64) -> Option<&Section> {
        if self.sections_disjoint && !self.sections_by_vaddr.is_empty() {
            let pos = self
                .sections_by_vaddr
                .partition_point(|&(va, _, _)| va <= vaddr);
            if pos > 0 {
                let &(va, end, idx) = &self.sections_by_vaddr[pos - 1];
                if vaddr >= va && vaddr < end {
                    return Some(&self.sections[idx]);
                }
            }
            return None;
        }
        self.sections.iter().find(|s| {
            s.size > 0 && vaddr >= s.vaddr && vaddr < s.vaddr.saturating_add(s.size)
        })
    }

    pub fn read_bytes(&self, vaddr: u64, len: usize) -> Option<&[u8]> {
        let sec = self.section_containing(vaddr)?;
        if sec.is_nobits {
            return None;
        }
        let off = (vaddr - sec.vaddr) as usize;
        let end = off.checked_add(len)?;
        if end <= sec.data.len() {
            Some(&sec.data[off..end])
        } else {
            None
        }
    }

    pub fn read_u32(&self, vaddr: u64) -> Option<u32> {
        let b = self.read_bytes(vaddr, 4)?;
        Some(match self.endian {
            Endianness::Little => u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
            Endianness::Big => u32::from_be_bytes([b[0], b[1], b[2], b[3]]),
        })
    }

    pub fn read_u64(&self, vaddr: u64) -> Option<u64> {
        let b = self.read_bytes(vaddr, 8)?;
        Some(match self.endian {
            Endianness::Little => u64::from_le_bytes([
                b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
            ]),
            Endianness::Big => u64::from_be_bytes([
                b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
            ]),
        })
    }

    /// Reads a null-terminated printable C string from non-executable data/rodata sections.
    pub fn read_cstring(&self, vaddr: u64) -> Option<String> {
        let sec = self.section_containing(vaddr)?;
        if sec.executable || sec.is_nobits {
            return None;
        }
        let off = (vaddr - sec.vaddr) as usize;
        if off >= sec.data.len() {
            return None;
        }
        let slice = &sec.data[off..];
        let mut end = 0;
        let max_len = slice.len().min(512);
        while end < max_len && slice[end] != 0 {
            let c = slice[end];
            if !is_c_string_byte(c) {
                return None;
            }
            end += 1;
        }
        if end == 0 || end >= max_len {
            return None;
        }
        // Reject 1-byte control characters like `0x0a 0x00` (almost always an integer `10` in a .rodata table).
        if end == 1 && !slice[0].is_ascii_graphic() {
            return None;
        }
        std::str::from_utf8(&slice[..end]).ok().map(|s| s.to_string())
    }

    pub fn symbol_at(&self, vaddr: u64) -> Option<&Symbol> {
        self.symbol_by_addr.get(&vaddr).map(|&i| &self.symbols[i])
    }

    pub fn find_symbol(&self, name: &str) -> Option<&Symbol> {
        self.symbols.iter().find(|s| s.name == name)
    }

    pub fn relocation_at(&self, vaddr: u64) -> Option<&Relocation> {
        self.reloc_by_addr.get(&vaddr).map(|&i| &self.relocations[i])
    }

    pub fn relocation_in_range(&self, start: u64, end: u64) -> Option<&Relocation> {
        let pos = self.relocs_by_vaddr.partition_point(|&(va, _)| va < start);
        self.relocs_by_vaddr
            .get(pos)
            .filter(|&&(va, _)| va < end)
            .map(|&(_, idx)| &self.relocations[idx])
    }

    /// Returns all discovered functions with inferred sizes.
    pub fn functions(&self, include_runtime_stubs: bool) -> Vec<FunctionSpan> {
        let mut funcs: Vec<(u64, u64, String, usize)> = Vec::new();
        for sym in &self.symbols {
            if sym.is_external || sym.kind != SymbolKind::Function {
                continue;
            }
            if !include_runtime_stubs && is_runtime_boilerplate(&sym.name) {
                continue;
            }
            let Some(sec) = self.section_containing(sym.addr) else {
                continue;
            };
            if !sec.executable {
                continue;
            }
            funcs.push((sym.addr, sym.size, sym.name.clone(), sec.index));
        }

        // Deduplicate by address, preferring longer/non-underscore names.
        funcs.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| b.1.cmp(&a.1)));
        let mut dedup: Vec<(u64, u64, String, usize)> = Vec::new();
        for f in funcs {
            if let Some(last) = dedup.last_mut()
                && last.0 == f.0 {
                    if last.2.starts_with('_') && !f.2.starts_with('_') {
                        *last = f;
                    }
                    continue;
                }
            dedup.push(f);
        }

        // Infer sizes when sym.size == 0 using the next symbol in the same executable section.
        let mut all_code_addrs: Vec<(usize, u64)> = self
            .symbols
            .iter()
            .filter(|s| !s.is_external && s.kind == SymbolKind::Function)
            .filter_map(|s| self.section_containing(s.addr).map(|sec| (sec.index, s.addr)))
            .collect();
        all_code_addrs.sort_unstable();
        all_code_addrs.dedup();

        let mut spans = Vec::with_capacity(dedup.len());
        for (addr, mut size, name, sec_idx) in dedup {
            let sec = &self.sections[sec_idx];
            let sec_end = sec.vaddr + sec.data.len() as u64;
            if size == 0 {
                let pos = all_code_addrs.partition_point(|&(s, a)| (s, a) <= (sec_idx, addr));
                let next_addr = all_code_addrs
                    .get(pos)
                    .filter(|&&(s, _)| s == sec_idx)
                    .map(|&(_, a)| a)
                    .unwrap_or(sec_end);
                size = next_addr.saturating_sub(addr);
            }
            let max_avail = sec_end.saturating_sub(addr);
            size = size.min(max_avail);
            if size > 0 {
                spans.push(FunctionSpan { name, addr, size });
            }
        }
        spans
    }

    /// Scans read-only / data sections for ASCII strings of at least `min_len`.
    pub fn extract_strings(&self, min_len: usize) -> Vec<(u64, String)> {
        let mut results = Vec::new();
        for sec in &self.sections {
            if sec.executable || sec.is_nobits || sec.data.is_empty() {
                continue;
            }
            let mut start = None;
            for (i, &b) in sec.data.iter().enumerate() {
                if is_printable_string_byte(b) {
                    if start.is_none() {
                        start = Some(i);
                    }
                } else {
                    if let Some(s) = start.take()
                        && i - s >= min_len
                            && let Ok(text) = std::str::from_utf8(&sec.data[s..i]) {
                                results.push((sec.vaddr + s as u64, text.to_string()));
                            }
                }
            }
            if let Some(s) = start
                && sec.data.len() - s >= min_len
                    && let Ok(text) = std::str::from_utf8(&sec.data[s..]) {
                        results.push((sec.vaddr + s as u64, text.to_string()));
                    }
        }
        results
    }
}

fn symbol_priority(sym: &Symbol) -> u8 {
    match sym.kind {
        SymbolKind::Function => 4,
        SymbolKind::Import => 3,
        SymbolKind::Object => 2,
        SymbolKind::Unknown => 1,
        SymbolKind::Section => 0,
    }
}

fn is_c_string_byte(b: u8) -> bool {
    (0x20..=0x7E).contains(&b) || matches!(b, b'\n' | b'\r' | b'\t')
}

fn is_printable_string_byte(b: u8) -> bool {
    (0x20..=0x7E).contains(&b) || b == b'\t'
}

pub fn is_runtime_boilerplate(name: &str) -> bool {
    matches!(
        name,
        "_start"
            | "_init"
            | "_fini"
            | "__libc_csu_init"
            | "__libc_csu_fini"
            | "deregister_tm_clones"
            | "register_tm_clones"
            | "__do_global_dtors_aux"
            | "frame_dummy"
            | "_dl_relocate_static_pie"
            | "__x86.get_pc_thunk.bx"
    ) || name.starts_with("__asan_")
        || name.starts_with("__gcov_")
        || name.starts_with(".L")
        || name.starts_with('$')
}

pub(crate) fn read_u16_le(data: &[u8], off: usize) -> Result<u16> {
    if off.checked_add(2).is_none_or(|end| end > data.len()) {
        return Err(Error::OutOfBounds {
            offset: off,
            len: data.len(),
        });
    }
    Ok(u16::from_le_bytes([data[off], data[off + 1]]))
}

pub(crate) fn read_u32_le(data: &[u8], off: usize) -> Result<u32> {
    if off.checked_add(4).is_none_or(|end| end > data.len()) {
        return Err(Error::OutOfBounds {
            offset: off,
            len: data.len(),
        });
    }
    Ok(u32::from_le_bytes([
        data[off],
        data[off + 1],
        data[off + 2],
        data[off + 3],
    ]))
}

pub(crate) fn read_u64_le(data: &[u8], off: usize) -> Result<u64> {
    if off.checked_add(8).is_none_or(|end| end > data.len()) {
        return Err(Error::OutOfBounds {
            offset: off,
            len: data.len(),
        });
    }
    Ok(u64::from_le_bytes([
        data[off],
        data[off + 1],
        data[off + 2],
        data[off + 3],
        data[off + 4],
        data[off + 5],
        data[off + 6],
        data[off + 7],
    ]))
}

pub(crate) fn read_cstr_from_table(table: &[u8], offset: usize) -> String {
    if offset >= table.len() {
        return String::new();
    }
    let slice = &table[offset..];
    let end = slice.iter().position(|&b| b == 0).unwrap_or(slice.len());
    String::from_utf8_lossy(&slice[..end]).into_owned()
}
