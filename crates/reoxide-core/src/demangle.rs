//! Multi-language binary detection and zero-dependency symbol demangling.
//!
//! Supports:
//! - **C++ Itanium ABI** (`_Z...`, `__Z...`, nested namespaces/classes, `const` methods,
//!   constructors/destructors, operators, templates, standard & back-reference substitutions)
//! - **C++ MSVC ABI** (`?...`, scoped names, constructors/destructors, basic parameter types)
//! - **Rust Legacy** (`_ZN...17h<16hex>E` with `$LT$`/`$GT$`/`$uXX$` escapes and hash stripping)
//! - **Rust v0** (`_R...` / `__R...` crate roots, nested paths, impls, generics, back-references)
//! - **Go** (section/symbol detection and package/receiver/method parsing)

use crate::loader::{Section, Symbol};
use std::fmt;
use std::str::FromStr;

/// Source programming language detected from binary sections and symbols.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum SourceLanguage {
    #[default]
    C,
    Cpp,
    Rust,
    Go,
}

impl fmt::Display for SourceLanguage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SourceLanguage::C => write!(f, "C"),
            SourceLanguage::Cpp => write!(f, "C++"),
            SourceLanguage::Rust => write!(f, "Rust"),
            SourceLanguage::Go => write!(f, "Go"),
        }
    }
}

/// Target output programming language for decompilation (`--lang c|cpp`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum TargetLanguage {
    #[default]
    C,
    Cpp,
}

impl TargetLanguage {
    /// Picks the natural output language for a detected source binary.
    pub fn from_source(src: SourceLanguage) -> Self {
        match src {
            SourceLanguage::Cpp => TargetLanguage::Cpp,
            SourceLanguage::C | SourceLanguage::Rust | SourceLanguage::Go => TargetLanguage::C,
        }
    }

    pub fn source_ext(self) -> &'static str {
        match self {
            TargetLanguage::C => "c",
            TargetLanguage::Cpp => "cpp",
        }
    }

    pub fn header_ext(self) -> &'static str {
        match self {
            TargetLanguage::C => "h",
            TargetLanguage::Cpp => "hpp",
        }
    }
}

impl fmt::Display for TargetLanguage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TargetLanguage::C => write!(f, "C"),
            TargetLanguage::Cpp => write!(f, "C++"),
        }
    }
}

impl FromStr for TargetLanguage {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.to_ascii_lowercase().as_str() {
            "c" => Ok(TargetLanguage::C),
            "cpp" | "c++" | "cxx" | "cc" => Ok(TargetLanguage::Cpp),
            other => Err(format!(
                "unsupported target language `{other}` (expected `c`, `cpp`, or `auto`)"
            )),
        }
    }
}

/// Structured result of demangling a symbol name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DemangledSymbol {
    pub raw: String,
    pub language: SourceLanguage,
    /// Enclosing scope path (e.g. `["math", "Vec2"]` or `["r", "calc"]`).
    pub scopes: Vec<String>,
    /// Unqualified symbol name (e.g. `"length"`, `"clamp_val"`, `"operator+"`).
    pub name: String,
    /// Decoded parameter type strings when present in the mangled name.
    pub param_types: Option<Vec<String>>,
    /// `true` for C++ `const`-qualified member functions.
    pub is_const_method: bool,
    /// `true` for constructors, destructors, operators, templates, or vtables/typeinfo.
    pub is_special: bool,
}

impl DemangledSymbol {
    /// Returns the scoped name without parameters (e.g. `"math::Vec2::length"`).
    pub fn qualified_name(&self) -> String {
        if self.scopes.is_empty() {
            self.name.clone()
        } else {
            format!("{}::{}", self.scopes.join("::"), self.name)
        }
    }

    /// Returns a human-readable display string (including parameter types and `const` if known).
    pub fn display_name(&self) -> String {
        let mut s = self.qualified_name();
        if let Some(params) = &self.param_types {
            s.push('(');
            s.push_str(&params.join(", "));
            s.push(')');
            if self.is_const_method {
                s.push_str(" const");
            }
        }
        s
    }

    /// True if all scopes and the unqualified name are plain C++ identifiers (safe for emitting
    /// `namespace ... { ... }` and direct calls without escaping).
    pub fn has_plain_cpp_ident(&self) -> bool {
        !self.is_special
            && is_plain_ident(&self.name)
            && self.scopes.iter().all(|s| is_plain_ident(s))
    }
}

fn is_plain_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// Detects the primary source language of a binary from its sections and symbol table.
pub fn detect_source_language(sections: &[Section], symbols: &[Symbol]) -> SourceLanguage {
    // 1. Go binaries have unmistakable dedicated runtime sections.
    for sec in sections {
        let n = sec.name.as_str();
        if matches!(
            n,
            ".gopclntab" | ".go.buildinfo" | ".gosymtab" | ".note.go.buildid" | "__gopclntab"
        ) {
            return SourceLanguage::Go;
        }
    }

    let mut has_rust = false;
    let mut has_cpp = false;
    let mut has_go = false;

    for sym in symbols {
        let n = sym.name.as_str();
        if n == "rust_eh_personality"
            || n == "rust_begin_unwind"
            || n == "_rust_eh_personality"
            || is_rust_v0_symbol(n)
            || is_rust_legacy_symbol(n)
        {
            has_rust = true;
            break;
        }
        if n == "runtime.main" || n == "runtime.goexit" || n == "main.main" {
            has_go = true;
        }
        if n == "__gxx_personality_v0"
            || n == "__cxa_throw"
            || n == "__cxa_begin_catch"
            || n.starts_with("_Z")
            || n.starts_with("__Z")
            || n.starts_with('?')
        {
            has_cpp = true;
        }
    }

    if has_rust {
        SourceLanguage::Rust
    } else if has_go {
        SourceLanguage::Go
    } else if has_cpp {
        SourceLanguage::Cpp
    } else {
        SourceLanguage::C
    }
}

/// Attempts to demangle a C++, Rust, or Go symbol name. Returns `None` for plain C symbols.
pub fn demangle_symbol(raw: &str) -> Option<DemangledSymbol> {
    if is_rust_v0_symbol(raw) {
        return demangle_rust_v0(raw);
    }
    if is_rust_legacy_symbol(raw) {
        return demangle_rust_legacy(raw);
    }
    if raw.starts_with("_Z") || raw.starts_with("__Z") {
        return demangle_itanium_cpp(raw);
    }
    if raw.starts_with('?') {
        return demangle_msvc_cpp(raw);
    }
    if let Some(go) = parse_go_symbol(raw) {
        return Some(go);
    }
    None
}

/// Convenience helper returning the demangled display name, or the original name for plain C symbols.
pub fn demangle_display(raw: &str) -> String {
    demangle_symbol(raw)
        .map(|d| d.display_name())
        .unwrap_or_else(|| raw.to_string())
}

fn is_rust_v0_symbol(s: &str) -> bool {
    let rest = s.strip_prefix("_R").or_else(|| s.strip_prefix("__R"));
    matches!(
        rest.and_then(|r| r.as_bytes().first().copied()),
        Some(b'N' | b'M' | b'X' | b'Y' | b'I' | b'C')
    )
}

fn is_rust_legacy_symbol(s: &str) -> bool {
    let body = s
        .strip_prefix("_ZN")
        .or_else(|| s.strip_prefix("__ZN"))
        .unwrap_or("");
    if body.is_empty() {
        return false;
    }
    // Rust legacy symbols end with `17h<16 lowercase hex digits>E`.
    if let Some(before_e) = body.strip_suffix('E')
        && before_e.len() >= 19
    {
        let tail = &before_e[before_e.len() - 19..];
        if let Some(hex) = tail.strip_prefix("17h") {
            return hex.len() == 16 && hex.bytes().all(|b| b.is_ascii_hexdigit());
        }
    }
    false
}

// ---------------------------------------------------------------------------
// Rust Legacy Demangler (`_ZN...17h<16hex>E`)
// ---------------------------------------------------------------------------

fn demangle_rust_legacy(raw: &str) -> Option<DemangledSymbol> {
    let mut rest = raw
        .strip_prefix("_ZN")
        .or_else(|| raw.strip_prefix("__ZN"))?;
    let mut parts: Vec<String> = Vec::new();
    while !rest.is_empty() && !rest.starts_with('E') {
        let (len, after_num) = parse_decimal(rest)?;
        if after_num.len() < len {
            return None;
        }
        let seg = &after_num[..len];
        rest = &after_num[len..];
        parts.push(decode_rust_legacy_segment(seg));
    }
    // Strip trailing `h<16hex>` hash component.
    if let Some(last) = parts.last()
        && last.len() == 17
        && last.starts_with('h')
        && last[1..].bytes().all(|b| b.is_ascii_hexdigit())
    {
        parts.pop();
    }
    let name = parts.pop()?;
    let is_special = !is_plain_ident(&name) || parts.iter().any(|p| !is_plain_ident(p));
    Some(DemangledSymbol {
        raw: raw.to_string(),
        language: SourceLanguage::Rust,
        scopes: parts,
        name,
        param_types: None,
        is_const_method: false,
        is_special,
    })
}

fn decode_rust_legacy_segment(seg: &str) -> String {
    let seg = seg.strip_prefix("_$").map_or(seg, |_| &seg[1..]);
    let mut out = String::with_capacity(seg.len());
    let bytes = seg.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'.' && bytes.get(i + 1) == Some(&b'.') {
            out.push_str("::");
            i += 2;
        } else if bytes[i] == b'$' {
            if let Some(rel_end) = seg[i + 1..].find('$') {
                let code = &seg[i + 1..i + 1 + rel_end];
                let decoded = match code {
                    "SP" => Some("@".to_string()),
                    "BP" => Some("*".to_string()),
                    "RF" => Some("&".to_string()),
                    "LT" => Some("<".to_string()),
                    "GT" => Some(">".to_string()),
                    "LP" => Some("(".to_string()),
                    "RP" => Some(")".to_string()),
                    "C" => Some(",".to_string()),
                    _ => code
                        .strip_prefix('u')
                        .and_then(|hex| u32::from_str_radix(hex, 16).ok())
                        .and_then(char::from_u32)
                        .map(|ch| ch.to_string()),
                };
                if let Some(d) = decoded {
                    out.push_str(&d);
                    i += rel_end + 2;
                    continue;
                }
            }
            out.push('$');
            i += 1;
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Rust v0 Demangler (`_R...`)
// ---------------------------------------------------------------------------

struct RustV0Parser<'a> {
    src: &'a str,
    pos: usize,
}

impl<'a> RustV0Parser<'a> {
    fn new(body: &'a str) -> Self {
        Self { src: body, pos: 0 }
    }

    fn peek(&self) -> Option<u8> {
        self.src.as_bytes().get(self.pos).copied()
    }

    fn next_byte(&mut self) -> Option<u8> {
        let b = self.peek()?;
        self.pos += 1;
        Some(b)
    }

    fn parse_base62(&mut self) -> Option<u64> {
        if self.peek() == Some(b'_') {
            self.pos += 1;
            return Some(0);
        }
        let mut val: u64 = 0;
        while let Some(b) = self.next_byte() {
            if b == b'_' {
                return Some(val + 1);
            }
            let d = match b {
                b'0'..=b'9' => (b - b'0') as u64,
                b'a'..=b'z' => (b - b'a' + 10) as u64,
                b'A'..=b'Z' => (b - b'A' + 36) as u64,
                _ => return None,
            };
            val = val.checked_mul(62)?.checked_add(d)?;
        }
        None
    }

    fn parse_opt_disambiguator(&mut self) {
        if self.peek() == Some(b's') {
            self.pos += 1;
            let _ = self.parse_base62();
        }
    }

    fn parse_ident(&mut self) -> Option<String> {
        let is_puny = if self.peek() == Some(b'u') {
            self.pos += 1;
            true
        } else {
            false
        };
        let start = self.pos;
        while let Some(b) = self.peek() {
            if b.is_ascii_digit() {
                self.pos += 1;
            } else {
                break;
            }
        }
        if self.pos == start {
            return None;
        }
        let len: usize = self.src[start..self.pos].parse().ok()?;
        if self.peek() == Some(b'_') {
            self.pos += 1;
        }
        if self.pos + len > self.src.len() {
            return None;
        }
        let text = &self.src[self.pos..self.pos + len];
        self.pos += len;
        let _ = is_puny;
        Some(text.to_string())
    }

    fn parse_path(&mut self, depth: usize) -> Option<Vec<String>> {
        if depth > 64 {
            return None;
        }
        let tag = self.next_byte()?;
        match tag {
            b'C' => {
                self.parse_opt_disambiguator();
                let crate_name = self.parse_ident()?;
                Some(vec![crate_name])
            }
            b'N' => {
                let ns = self.next_byte()?;
                let mut parent = self.parse_path(depth + 1)?;
                self.parse_opt_disambiguator();
                let ident = self.parse_ident()?;
                if !ident.is_empty() {
                    parent.push(ident);
                } else if ns == b'C' {
                    parent.push("{closure}".to_string());
                } else if ns == b'S' {
                    parent.push("{shim}".to_string());
                }
                Some(parent)
            }
            b'M' => {
                // Inherent impl: `M <impl-path> <type>`
                self.parse_opt_disambiguator();
                let _ = self.parse_path(depth + 1)?;
                let ty = self.parse_type(depth + 1)?;
                Some(vec![format!("<{ty}>")])
            }
            b'X' => {
                // Trait impl: `X <impl-path> <type> <trait-path>`
                self.parse_opt_disambiguator();
                let _ = self.parse_path(depth + 1)?;
                let ty = self.parse_type(depth + 1)?;
                let tr = self.parse_path(depth + 1)?.join("::");
                Some(vec![format!("<{ty} as {tr}>")])
            }
            b'Y' => {
                let ty = self.parse_type(depth + 1)?;
                let tr = self.parse_path(depth + 1)?.join("::");
                Some(vec![format!("<{ty} as {tr}>")])
            }
            b'I' => {
                // Generic args: `I <path> <args...> E`
                let mut base = self.parse_path(depth + 1)?;
                let mut args = Vec::new();
                while let Some(b) = self.peek() {
                    if b == b'E' {
                        self.pos += 1;
                        break;
                    }
                    if b == b'L' {
                        self.pos += 1;
                        let _ = self.parse_base62();
                        continue;
                    }
                    if b == b'K' {
                        self.pos += 1;
                        let _ = self.parse_const(depth + 1);
                        args.push("_".to_string());
                        continue;
                    }
                    args.push(self.parse_type(depth + 1)?);
                }
                if !args.is_empty()
                    && let Some(last) = base.last_mut()
                {
                    last.push('<');
                    last.push_str(&args.join(", "));
                    last.push('>');
                }
                Some(base)
            }
            b'B' => {
                let target = self.parse_base62()? as usize;
                if target >= self.src.len() {
                    return None;
                }
                let mut sub = RustV0Parser {
                    src: self.src,
                    pos: target,
                };
                sub.parse_path(depth + 1)
            }
            _ => None,
        }
    }

    fn parse_const(&mut self, depth: usize) -> Option<String> {
        if depth > 64 {
            return None;
        }
        if self.peek() == Some(b'p') {
            self.pos += 1;
            return Some("_".to_string());
        }
        let _ty = self.parse_type(depth + 1)?;
        if self.peek() == Some(b'n') {
            self.pos += 1;
        }
        let start = self.pos;
        while let Some(b) = self.next_byte() {
            if b == b'_' {
                return Some(self.src[start..self.pos - 1].to_string());
            }
        }
        None
    }

    fn parse_type(&mut self, depth: usize) -> Option<String> {
        if depth > 64 {
            return None;
        }
        let b = self.peek()?;
        let prim = match b {
            b'a' => Some("i8"),
            b'b' => Some("bool"),
            b'c' => Some("char"),
            b'd' => Some("f64"),
            b'e' => Some("str"),
            b'f' => Some("f32"),
            b'h' => Some("u8"),
            b'i' => Some("isize"),
            b'j' => Some("usize"),
            b'l' => Some("i32"),
            b'm' => Some("u32"),
            b'n' => Some("i128"),
            b'o' => Some("u128"),
            b's' => Some("i16"),
            b't' => Some("u16"),
            b'u' => Some("()"),
            b'v' => Some("..."),
            b'x' => Some("i64"),
            b'y' => Some("u64"),
            b'z' => Some("!"),
            b'p' => Some("_"),
            _ => None,
        };
        if let Some(p) = prim {
            self.pos += 1;
            return Some(p.to_string());
        }
        match b {
            b'R' | b'Q' => {
                self.pos += 1;
                if self.peek() == Some(b'L') {
                    self.pos += 1;
                    let _ = self.parse_base62();
                }
                let inner = self.parse_type(depth + 1)?;
                Some(if b == b'Q' {
                    format!("&mut {inner}")
                } else {
                    format!("&{inner}")
                })
            }
            b'P' | b'O' => {
                self.pos += 1;
                let inner = self.parse_type(depth + 1)?;
                Some(if b == b'O' {
                    format!("*mut {inner}")
                } else {
                    format!("*const {inner}")
                })
            }
            b'S' => {
                self.pos += 1;
                let inner = self.parse_type(depth + 1)?;
                Some(format!("[{inner}]"))
            }
            b'A' => {
                self.pos += 1;
                let inner = self.parse_type(depth + 1)?;
                let len = self.parse_const(depth + 1).unwrap_or_else(|| "_".into());
                Some(format!("[{inner}; {len}]"))
            }
            b'T' => {
                self.pos += 1;
                let mut elems = Vec::new();
                while let Some(c) = self.peek() {
                    if c == b'E' {
                        self.pos += 1;
                        break;
                    }
                    elems.push(self.parse_type(depth + 1)?);
                }
                Some(format!("({})", elems.join(", ")))
            }
            b'B' => {
                self.pos += 1;
                let target = self.parse_base62()? as usize;
                if target >= self.src.len() {
                    return None;
                }
                let mut sub = RustV0Parser {
                    src: self.src,
                    pos: target,
                };
                sub.parse_type(depth + 1)
            }
            _ => Some(self.parse_path(depth + 1)?.join("::")),
        }
    }
}

fn demangle_rust_v0(raw: &str) -> Option<DemangledSymbol> {
    let body = raw
        .strip_prefix("_R")
        .or_else(|| raw.strip_prefix("__R"))?;
    let mut parser = RustV0Parser::new(body);
    let mut parts = parser.parse_path(0)?;
    let name = parts.pop()?;
    let is_special = !is_plain_ident(&name) || parts.iter().any(|p| !is_plain_ident(p));
    Some(DemangledSymbol {
        raw: raw.to_string(),
        language: SourceLanguage::Rust,
        scopes: parts,
        name,
        param_types: None,
        is_const_method: false,
        is_special,
    })
}

// ---------------------------------------------------------------------------
// Itanium C++ ABI Demangler (`_Z...` / `__Z...`)
// ---------------------------------------------------------------------------

struct ItaniumParser<'a> {
    src: &'a str,
    pos: usize,
    subs: Vec<String>,
    is_const_method: bool,
    is_special: bool,
}

impl<'a> ItaniumParser<'a> {
    fn new(body: &'a str) -> Self {
        Self {
            src: body,
            pos: 0,
            subs: Vec::new(),
            is_const_method: false,
            is_special: false,
        }
    }

    fn rem(&self) -> &'a str {
        &self.src[self.pos..]
    }

    fn peek(&self) -> Option<u8> {
        self.src.as_bytes().get(self.pos).copied()
    }

    fn next_byte(&mut self) -> Option<u8> {
        let b = self.peek()?;
        self.pos += 1;
        Some(b)
    }

    fn push_sub(&mut self, s: String) {
        if !s.is_empty() && self.subs.last().map(|x| x.as_str()) != Some(s.as_str()) {
            self.subs.push(s);
        }
    }

    fn parse_source_name(&mut self) -> Option<String> {
        let (len, after) = parse_decimal(self.rem())?;
        if after.len() < len {
            return None;
        }
        let consumed_digits = self.rem().len() - after.len();
        self.pos += consumed_digits;
        let name = &self.src[self.pos..self.pos + len];
        self.pos += len;
        Some(name.to_string())
    }

    fn parse_substitution(&mut self) -> Option<String> {
        if self.peek() != Some(b'S') {
            return None;
        }
        let next = self.src.as_bytes().get(self.pos + 1).copied()?;
        let std_sub = match next {
            b't' => Some("std"),
            b'a' => Some("std::allocator"),
            b'b' => Some("std::basic_string"),
            b's' => Some("std::string"),
            b'i' => Some("std::istream"),
            b'o' => Some("std::ostream"),
            b'd' => Some("std::iostream"),
            _ => None,
        };
        if let Some(s) = std_sub {
            self.pos += 2;
            return Some(s.to_string());
        }
        self.pos += 1; // skip 'S'
        if self.peek() == Some(b'_') {
            self.pos += 1;
            return self.subs.first().cloned();
        }
        let mut idx: usize = 0;
        while let Some(b) = self.next_byte() {
            if b == b'_' {
                return self.subs.get(idx + 1).cloned();
            }
            let d = match b {
                b'0'..=b'9' => (b - b'0') as usize,
                b'A'..=b'Z' => (b - b'A' + 10) as usize,
                _ => return None,
            };
            idx = idx.checked_mul(36)?.checked_add(d)?;
        }
        None
    }

    fn parse_operator_name(&mut self) -> Option<&'static str> {
        if self.rem().len() < 2 {
            return None;
        }
        let two = &self.rem()[..2];
        let op = match two {
            "nw" => "operator new",
            "na" => "operator new[]",
            "dl" => "operator delete",
            "da" => "operator delete[]",
            "ps" => "operator+",
            "ng" => "operator-",
            "ad" => "operator&",
            "de" => "operator*",
            "co" => "operator~",
            "pl" => "operator+",
            "mi" => "operator-",
            "ml" => "operator*",
            "dv" => "operator/",
            "rm" => "operator%",
            "an" => "operator&",
            "or" => "operator|",
            "eo" => "operator^",
            "aS" => "operator=",
            "pL" => "operator+=",
            "mI" => "operator-=",
            "mL" => "operator*=",
            "dV" => "operator/=",
            "rM" => "operator%=",
            "aN" => "operator&=",
            "oR" => "operator|=",
            "eO" => "operator^=",
            "ls" => "operator<<",
            "rs" => "operator>>",
            "lS" => "operator<<=",
            "rS" => "operator>>=",
            "eq" => "operator==",
            "ne" => "operator!=",
            "lt" => "operator<",
            "gt" => "operator>",
            "le" => "operator<=",
            "ge" => "operator>=",
            "ss" => "operator<=>",
            "nt" => "operator!",
            "aa" => "operator&&",
            "oo" => "operator||",
            "pp" => "operator++",
            "mm" => "operator--",
            "cm" => "operator,",
            "pm" => "operator->*",
            "pt" => "operator->",
            "cl" => "operator()",
            "ix" => "operator[]",
            _ => return None,
        };
        self.pos += 2;
        self.is_special = true;
        Some(op)
    }

    fn parse_template_args(&mut self, depth: usize) -> Option<String> {
        if depth > 32 || self.next_byte() != Some(b'I') {
            return None;
        }
        self.is_special = true;
        let mut args = Vec::new();
        while let Some(b) = self.peek() {
            if b == b'E' {
                self.pos += 1;
                break;
            }
            if b == b'L' {
                // Literal template arg: `L <type> <value> E`
                self.pos += 1;
                let _ty = self.parse_type(depth + 1)?;
                let val_start = self.pos;
                while let Some(c) = self.peek() {
                    if c == b'E' {
                        break;
                    }
                    self.pos += 1;
                }
                let val = self.src[val_start..self.pos].to_string();
                if self.peek() == Some(b'E') {
                    self.pos += 1;
                }
                args.push(val);
            } else {
                args.push(self.parse_type(depth + 1)?);
            }
        }
        Some(format!("<{}>", args.join(", ")))
    }

    fn parse_nested_name(&mut self, depth: usize) -> Option<Vec<String>> {
        if depth > 32 || self.next_byte() != Some(b'N') {
            return None;
        }
        // Optional CV-qualifiers and ref-qualifiers on member function.
        loop {
            match self.peek() {
                Some(b'K') => {
                    self.is_const_method = true;
                    self.pos += 1;
                }
                Some(b'V' | b'r' | b'R' | b'O') => {
                    self.pos += 1;
                }
                _ => break,
            }
        }
        let mut parts: Vec<String> = Vec::new();
        let mut prefix_so_far = String::new();
        while let Some(b) = self.peek() {
            if b == b'E' {
                self.pos += 1;
                break;
            }
            let seg = if b == b'S' {
                let s = self.parse_substitution()?;
                for piece in s.split("::") {
                    parts.push(piece.to_string());
                }
                prefix_so_far = parts.join("::");
                continue;
            } else if b == b'I' {
                let targs = self.parse_template_args(depth + 1)?;
                if let Some(last) = parts.last_mut() {
                    last.push_str(&targs);
                }
                prefix_so_far = parts.join("::");
                self.push_sub(prefix_so_far.clone());
                continue;
            } else if b == b'C' && matches!(self.src.as_bytes().get(self.pos + 1), Some(b'1' | b'2' | b'3')) {
                self.pos += 2;
                self.is_special = true;
                parts.last().cloned().unwrap_or_else(|| "ctor".to_string())
            } else if b == b'D' && matches!(self.src.as_bytes().get(self.pos + 1), Some(b'0' | b'1' | b'2')) {
                self.pos += 2;
                self.is_special = true;
                let cls = parts.last().cloned().unwrap_or_else(|| "dtor".to_string());
                format!("~{cls}")
            } else if b.is_ascii_digit() {
                self.parse_source_name()?
            } else {
                self.parse_operator_name()?.to_string()
            };
            parts.push(seg);
            if !prefix_so_far.is_empty() {
                prefix_so_far.push_str("::");
            }
            if let Some(last) = parts.last() {
                prefix_so_far.push_str(last);
            }
            // Don't add the very final segment before `E` to substitutions (per Itanium ABI).
            if self.peek() != Some(b'E') {
                self.push_sub(prefix_so_far.clone());
            }
        }
        if parts.is_empty() {
            None
        } else {
            Some(parts)
        }
    }

    fn parse_type(&mut self, depth: usize) -> Option<String> {
        if depth > 32 {
            return None;
        }
        let b = self.peek()?;
        match b {
            b'P' => {
                self.pos += 1;
                let inner = self.parse_type(depth + 1)?;
                let out = if inner.ends_with('*') {
                    format!("{inner}*")
                } else {
                    format!("{inner} *")
                };
                self.push_sub(out.clone());
                Some(out)
            }
            b'R' => {
                self.pos += 1;
                let inner = self.parse_type(depth + 1)?;
                let out = format!("{inner} &");
                self.push_sub(out.clone());
                Some(out)
            }
            b'O' => {
                self.pos += 1;
                let inner = self.parse_type(depth + 1)?;
                let out = format!("{inner} &&");
                self.push_sub(out.clone());
                Some(out)
            }
            b'K' => {
                self.pos += 1;
                let inner = self.parse_type(depth + 1)?;
                let out = format!("const {inner}");
                self.push_sub(out.clone());
                Some(out)
            }
            b'V' => {
                self.pos += 1;
                let inner = self.parse_type(depth + 1)?;
                let out = format!("volatile {inner}");
                self.push_sub(out.clone());
                Some(out)
            }
            b'r' => {
                self.pos += 1;
                let inner = self.parse_type(depth + 1)?;
                Some(inner)
            }
            b'S' => {
                let mut base = self.parse_substitution()?;
                if self.peek() == Some(b'I') {
                    let targs = self.parse_template_args(depth + 1)?;
                    base.push_str(&targs);
                    self.push_sub(base.clone());
                }
                Some(base)
            }
            b'N' => {
                let parts = self.parse_nested_name(depth + 1)?;
                let out = parts.join("::");
                self.push_sub(out.clone());
                Some(out)
            }
            b'0'..=b'9' => {
                let mut name = self.parse_source_name()?;
                self.push_sub(name.clone());
                if self.peek() == Some(b'I') {
                    let targs = self.parse_template_args(depth + 1)?;
                    name.push_str(&targs);
                    self.push_sub(name.clone());
                }
                Some(name)
            }
            b'D' => {
                self.pos += 1;
                let c2 = self.next_byte()?;
                let s = match c2 {
                    b'i' => "char32_t",
                    b's' => "char16_t",
                    b'u' => "char8_t",
                    b'n' => "std::nullptr_t",
                    _ => return None,
                };
                Some(s.to_string())
            }
            _ => {
                let prim = match b {
                    b'v' => "void",
                    b'w' => "wchar_t",
                    b'b' => "bool",
                    b'c' => "char",
                    b'a' => "signed char",
                    b'h' => "unsigned char",
                    b's' => "short",
                    b't' => "unsigned short",
                    b'i' => "int",
                    b'j' => "unsigned int",
                    b'l' => "long",
                    b'm' => "unsigned long",
                    b'x' => "long long",
                    b'y' => "unsigned long long",
                    b'f' => "float",
                    b'd' => "double",
                    b'e' => "long double",
                    b'z' => "...",
                    _ => return None,
                };
                self.pos += 1;
                Some(prim.to_string())
            }
        }
    }
}

fn demangle_itanium_cpp(raw: &str) -> Option<DemangledSymbol> {
    let body = raw
        .strip_prefix("_Z")
        .or_else(|| raw.strip_prefix("__Z"))?;
    if body.is_empty() {
        return None;
    }

    // Handle common special C++ RTTI / vtable / guard symbols.
    if let Some((prefix, rest)) = [
        ("vtable for ", "TV"),
        ("typeinfo for ", "TI"),
        ("typeinfo name for ", "TS"),
        ("guard variable for ", "GV"),
    ]
    .iter()
    .find_map(|&(label, tag)| body.strip_prefix(tag).map(|r| (label, r)))
    {
        let mut p = ItaniumParser::new(rest);
        if let Some(ty) = p.parse_type(0) {
            return Some(DemangledSymbol {
                raw: raw.to_string(),
                language: SourceLanguage::Cpp,
                scopes: Vec::new(),
                name: format!("{prefix}{ty}"),
                param_types: None,
                is_const_method: false,
                is_special: true,
            });
        }
    }

    let mut p = ItaniumParser::new(body);
    let mut parts = match p.peek()? {
        b'N' => p.parse_nested_name(0)?,
        b'S' if p.rem().starts_with("St") => {
            p.pos += 2;
            let name = if p.peek()?.is_ascii_digit() {
                p.parse_source_name()?
            } else {
                p.parse_operator_name()?.to_string()
            };
            let mut v = vec!["std".to_string(), name];
            if p.peek() == Some(b'I') {
                let targs = p.parse_template_args(0)?;
                if let Some(last) = v.last_mut() {
                    last.push_str(&targs);
                }
            }
            v
        }
        b'0'..=b'9' => {
            let mut name = p.parse_source_name()?;
            if p.peek() == Some(b'I') {
                let targs = p.parse_template_args(0)?;
                name.push_str(&targs);
            }
            vec![name]
        }
        _ => {
            let op = p.parse_operator_name()?.to_string();
            vec![op]
        }
    };

    // Strip compiler clone suffixes (`.isra.0`, `.constprop.0`, `.part.0`) before parsing params.
    let mut param_types = None;
    let rem_clean = p.rem().split('.').next().unwrap_or("");
    if !rem_clean.is_empty() {
        let mut params = Vec::new();
        let saved_end = p.pos + rem_clean.len();
        let mut ok = true;
        while p.pos < saved_end {
            if let Some(ty) = p.parse_type(0) {
                params.push(ty);
            } else {
                ok = false;
                break;
            }
        }
        if ok {
            if params.len() == 1 && params[0] == "void" {
                params.clear();
            }
            param_types = Some(params);
        }
    }

    let name = parts.pop()?;
    Some(DemangledSymbol {
        raw: raw.to_string(),
        language: SourceLanguage::Cpp,
        scopes: parts,
        name,
        param_types,
        is_const_method: p.is_const_method,
        is_special: p.is_special,
    })
}

// ---------------------------------------------------------------------------
// MSVC C++ Demangler (`?...`)
// ---------------------------------------------------------------------------

fn demangle_msvc_cpp(raw: &str) -> Option<DemangledSymbol> {
    let rest = raw.strip_prefix('?')?;
    let mut is_special = false;
    let (first_name, after_first) = if let Some(r) = rest.strip_prefix("?0") {
        is_special = true;
        ("__ctor__", r)
    } else if let Some(r) = rest.strip_prefix("?1") {
        is_special = true;
        ("__dtor__", r)
    } else if let Some(r) = rest.strip_prefix("?2") {
        is_special = true;
        ("operator new", r)
    } else if let Some(r) = rest.strip_prefix("?3") {
        is_special = true;
        ("operator delete", r)
    } else {
        let at = rest.find('@')?;
        (&rest[..at], &rest[at + 1..])
    };

    let mut rev_scopes: Vec<String> = Vec::new();
    let mut cur = after_first;
    while !cur.is_empty() {
        if let Some(after_end) = cur.strip_prefix('@') {
            cur = after_end;
            break;
        }
        let at = cur.find('@')?;
        rev_scopes.push(cur[..at].to_string());
        cur = &cur[at + 1..];
    }
    rev_scopes.reverse();

    let name = match first_name {
        "__ctor__" => rev_scopes.last().cloned().unwrap_or_else(|| "ctor".into()),
        "__dtor__" => format!(
            "~{}",
            rev_scopes.last().cloned().unwrap_or_else(|| "dtor".into())
        ),
        other => other.to_string(),
    };

    // Detect `const` member function qualifier in MSVC access/cv code (e.g. `QEBA...` / `AEBA...`).
    let is_const_method = cur.starts_with("QEB")
        || cur.starts_with("AEB")
        || cur.starts_with("IEB")
        || cur.starts_with("QAB")
        || cur.starts_with("AAB");

    Some(DemangledSymbol {
        raw: raw.to_string(),
        language: SourceLanguage::Cpp,
        scopes: rev_scopes,
        name,
        param_types: None,
        is_const_method,
        is_special,
    })
}

// ---------------------------------------------------------------------------
// Go Symbol Parser (`pkg.Func`, `pkg.(*Type).Method`)
// ---------------------------------------------------------------------------

fn parse_go_symbol(raw: &str) -> Option<DemangledSymbol> {
    // Only recognize unmistakable Go receiver method syntax like `main.(*Box).Add` or `pkg.(Type).Method`.
    if raw.contains(".(") && raw.contains(").") {
        let dot_paren = raw.find(".(")?;
        let close_dot = raw[dot_paren + 2..].find(").")? + dot_paren + 2;
        let pkg = &raw[..dot_paren];
        let recv = &raw[dot_paren + 2..close_dot];
        let method = &raw[close_dot + 2..];
        if !pkg.is_empty() && !recv.is_empty() && !method.is_empty() {
            return Some(DemangledSymbol {
                raw: raw.to_string(),
                language: SourceLanguage::Go,
                scopes: vec![pkg.to_string(), recv.trim_start_matches('*').to_string()],
                name: method.to_string(),
                param_types: None,
                is_const_method: false,
                is_special: true,
            });
        }
    }
    None
}

fn parse_decimal(s: &str) -> Option<(usize, &str)> {
    let end = s
        .bytes()
        .take_while(|b| b.is_ascii_digit())
        .count();
    if end == 0 {
        return None;
    }
    let n: usize = s[..end].parse().ok()?;
    Some((n, &s[end..]))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn demangles_itanium_cpp_functions_namespaces_and_methods() {
        let d = demangle_symbol("_ZN4math9clamp_valEiii").unwrap();
        assert_eq!(d.language, SourceLanguage::Cpp);
        assert_eq!(d.scopes, vec!["math"]);
        assert_eq!(d.name, "clamp_val");
        assert_eq!(d.display_name(), "math::clamp_val(int, int, int)");
        assert!(d.has_plain_cpp_ident());

        let m = demangle_symbol("_ZNK4math4Vec26lengthEv").unwrap();
        assert_eq!(m.scopes, vec!["math", "Vec2"]);
        assert_eq!(m.name, "length");
        assert!(m.is_const_method);
        assert_eq!(m.display_name(), "math::Vec2::length() const");

        let ov = demangle_symbol("_Z14add_overloadeddd").unwrap();
        assert!(ov.scopes.is_empty());
        assert_eq!(ov.name, "add_overloaded");
        assert_eq!(ov.display_name(), "add_overloaded(double, double)");

        let op_new = demangle_symbol("_Znwm").unwrap();
        assert_eq!(op_new.display_name(), "operator new(unsigned long)");
        assert!(op_new.is_special);
    }

    #[test]
    fn demangles_msvc_cpp_symbols() {
        let d = demangle_symbol("?length@Vec2@math@@QEBANXZ").unwrap();
        assert_eq!(d.language, SourceLanguage::Cpp);
        assert_eq!(d.scopes, vec!["math", "Vec2"]);
        assert_eq!(d.name, "length");
        assert!(d.is_const_method);

        let ctor = demangle_symbol("??0Widget@ui@@QEAA@H@Z").unwrap();
        assert_eq!(ctor.qualified_name(), "ui::Widget::Widget");
        assert!(ctor.is_special);
    }

    #[test]
    fn demangles_rust_v0_and_legacy_symbols() {
        let v0 = demangle_symbol("_RNvNtCshNomWfStjau_1r4calc7mul_add").unwrap();
        assert_eq!(v0.language, SourceLanguage::Rust);
        assert_eq!(v0.qualified_name(), "r::calc::mul_add");

        let leg = demangle_symbol("_ZN4calc7mul_add17h0123456789abcdefE").unwrap();
        assert_eq!(leg.language, SourceLanguage::Rust);
        assert_eq!(leg.qualified_name(), "calc::mul_add");
    }

    #[test]
    fn parses_go_receiver_symbols() {
        let g = demangle_symbol("main.(*Box).Add").unwrap();
        assert_eq!(g.language, SourceLanguage::Go);
        assert_eq!(g.qualified_name(), "main::Box::Add");
    }
}
