use reoxide_core::arch::disassemble_range;
use reoxide_core::cfg::format_cfg_dot;
use reoxide_core::codegen::EmitOptions;
use reoxide_core::demangle::{demangle_display, demangle_symbol};
use reoxide_core::{sanitize_file_stem, Engine, TargetLanguage};
use std::env;
use std::io::{self, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process;
use std::str::FromStr;

enum CliError {
    BrokenPipe,
    Message(String),
}

impl From<String> for CliError {
    fn from(s: String) -> Self {
        Self::Message(s)
    }
}

impl From<io::Error> for CliError {
    fn from(err: io::Error) -> Self {
        if err.kind() == io::ErrorKind::BrokenPipe {
            Self::BrokenPipe
        } else {
            Self::Message(err.to_string())
        }
    }
}

fn print_usage() {
    eprintln!(
        "\
ReOxide — Zero-Dependency Rust Disassembler & Idiomatic C/C++ Decompiler

USAGE:
    reoxide <COMMAND> <BINARY> [OPTIONS]

COMMANDS:
    info      <binary>                     Show binary format, arch, detected language, entry point
    sections  <binary>                     List all sections with virtual addresses and permissions
    symbols   <binary> [--all] [--raw]     List functions and symbols (demangled by default)
    strings   <binary> [--min-len N]       Extract printable strings from read-only/data sections
    disasm    <binary> [func|0xaddr]       Disassemble a function (or all user functions)
    ir        <binary> <func|0xaddr>       Print optimized Medium-Level IR for a function
    cfg       <binary> <func|0xaddr>       Export Control Flow Graph in Graphviz DOT format
    decompile <binary> [func|0xaddr]       Decompile function(s) into clean idiomatic C or C++ code
              [--lang auto|c|cpp]          Target output language (default: auto from binary)
              [--all] [--headers]          (auto-inserts the required #include <...> lines)
              [--no-includes] [-o out.c]
              [--split [-o dir]]           Split into per-function .c/.cpp + shared .h/.hpp (+ globals)
                                           in the binary's directory (or custom dir via -o)
"
    );
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        print_usage();
        return;
    }

    let stdout = io::stdout();
    let mut out = BufWriter::new(stdout.lock());
    let res = run(&args, &mut out).and_then(|()| out.flush().map_err(CliError::from));
    match res {
        Ok(()) | Err(CliError::BrokenPipe) => {}
        Err(CliError::Message(msg)) => {
            let _ = writeln!(io::stderr(), "error: {msg}");
            process::exit(1);
        }
    }
}

fn run(args: &[String], out: &mut impl Write) -> Result<(), CliError> {
    let cmd = args[0].as_str();
    if args.len() < 2 {
        print_usage();
        return Err("missing <BINARY> path".to_string().into());
    }
    let path = &args[1];
    let rest = &args[2..];

    let engine = Engine::from_file(path).map_err(|e| e.to_string())?;
    let img = &engine.image;

    match cmd {
        "info" => {
            writeln!(out, "File:        {path}")?;
            writeln!(out, "Format:      {}", img.format)?;
            writeln!(out, "Arch:        {}", img.arch)?;
            if let Some(ref variant) = img.arch_variant {
                writeln!(out, "Variant:     {variant}")?;
            }
            writeln!(out, "Language:    {}", img.source_language)?;
            writeln!(out, "Endianness:  {:?}", img.endian)?;
            writeln!(out, "Entry Point: {:#x}", img.entry_point)?;
            writeln!(out, "Image Base:  {:#x}", img.image_base)?;
            writeln!(out, "Sections:    {}", img.sections.len())?;
            writeln!(out, "Symbols:     {}", img.symbols.len())?;
            writeln!(out, "Functions:   {}", img.functions(false).len())?;
        }
        "sections" => {
            writeln!(
                out,
                "{:<4} {:<24} {:<14} {:<10} {:<10} PERMS",
                "IDX", "NAME", "VADDR", "SIZE", "OFFSET"
            )?;
            for s in &img.sections {
                if s.name.is_empty() && s.size == 0 {
                    continue;
                }
                let perms = format!(
                    "{}{}{}",
                    if s.readable { 'r' } else { '-' },
                    if s.writable { 'w' } else { '-' },
                    if s.executable { 'x' } else { '-' }
                );
                writeln!(
                    out,
                    "{:<4} {:<24} {:#012x}   {:#08x}   {:#08x}   {}",
                    s.index, s.name, s.vaddr, s.size, s.file_offset, perms
                )?;
            }
        }
        "symbols" => {
            let show_all = rest.iter().any(|a| a == "--all");
            let raw_names = rest.iter().any(|a| a == "--raw");
            let fmt_name = |name: &str| -> String {
                if raw_names {
                    name.to_string()
                } else {
                    demangle_display(name)
                }
            };
            if show_all {
                writeln!(out, "{:<14} {:<10} {:<10} NAME", "ADDR", "SIZE", "KIND")?;
                for sym in &img.symbols {
                    writeln!(
                        out,
                        "{:#012x}   {:#08x}   {:<10} {}",
                        sym.addr,
                        sym.size,
                        format!("{:?}", sym.kind),
                        fmt_name(&sym.name)
                    )?;
                }
            } else {
                writeln!(out, "{:<14} {:<10} FUNCTION", "ADDR", "SIZE")?;
                for f in img.functions(false) {
                    writeln!(out, "{:#012x}   {:#08x}   {}", f.addr, f.size, fmt_name(&f.name))?;
                }
            }
        }
        "strings" => {
            let mut min_len = 4usize;
            if let Some(pos) = rest.iter().position(|a| a == "--min-len")
                && let Some(v) = rest.get(pos + 1)
            {
                min_len = v.parse().unwrap_or(4);
            }
            for (addr, text) in img.extract_strings(min_len) {
                writeln!(out, "{addr:#010x}: {text:?}")?;
            }
        }
        "disasm" => {
            let target = rest.iter().find(|a| !a.starts_with("--"));
            let spans = if let Some(t) = target {
                vec![engine.find_function(t).map_err(|e| e.to_string())?]
            } else {
                img.functions(false)
            };
            for (idx, sp) in spans.iter().enumerate() {
                if idx > 0 {
                    writeln!(out)?;
                }
                let display = demangle_display(&sp.name);
                writeln!(out, "<{display}> ({:#x}, {} bytes):", sp.addr, sp.size)?;
                let insns =
                    disassemble_range(img, sp.addr, sp.size).map_err(|e| e.to_string())?;
                for insn in insns {
                    writeln!(out, "  {}", insn.format_disasm())?;
                }
            }
        }
        "ir" => {
            let target = rest
                .first()
                .ok_or_else(|| "missing function name or address for `ir`".to_string())?;
            let span = engine.find_function(target).map_err(|e| e.to_string())?;
            let sigs = engine.compute_signatures_for(&span);
            let ir = engine
                .lift_and_analyze(&span, &sigs)
                .map_err(|e| e.to_string())?;
            write!(out, "{}", ir.format_ir())?;
        }
        "cfg" => {
            let target = rest
                .first()
                .ok_or_else(|| "missing function name or address for `cfg`".to_string())?;
            let span = engine.find_function(target).map_err(|e| e.to_string())?;
            let sigs = engine.compute_signatures_for(&span);
            let ir = engine
                .lift_and_analyze(&span, &sigs)
                .map_err(|e| e.to_string())?;
            write!(out, "{}", format_cfg_dot(&ir))?;
        }
        "decompile" => {
            let mut show_all = false;
            let mut split = false;
            let mut lang_opt: Option<TargetLanguage> = None;
            let mut opts = EmitOptions::default();
            let mut output: Option<&str> = None;
            let mut target: Option<&str> = None;
            let mut it = rest.iter();
            while let Some(a) = it.next() {
                if let Some(val) = a.strip_prefix("--lang=") {
                    lang_opt = parse_cli_lang(val)?;
                    continue;
                }
                match a.as_str() {
                    "--all" => show_all = true,
                    "--split" => split = true,
                    "--headers" => opts.include_header_comment = true,
                    "--no-includes" => opts.emit_includes = false,
                    "--lang" => {
                        let val = it.next().ok_or_else(|| {
                            "missing language after `--lang` (c|cpp|auto)".to_string()
                        })?;
                        lang_opt = parse_cli_lang(val)?;
                    }
                    "-o" | "--output" => {
                        output = Some(
                            it.next()
                                .ok_or_else(|| format!("missing path after `{a}`"))?,
                        );
                    }
                    s if s.starts_with('-') => {
                        return Err(format!("unknown option `{s}` for `decompile`").into());
                    }
                    s => target = Some(s),
                }
            }
            opts.lang = lang_opt.unwrap_or_else(|| TargetLanguage::from_source(img.source_language));

            if split {
                let bin_path = Path::new(path);
                let out_dir = match output {
                    Some(dir) => PathBuf::from(dir),
                    None => match bin_path.parent() {
                        Some(p) if !p.as_os_str().is_empty() => p.to_path_buf(),
                        _ => PathBuf::from("."),
                    },
                };
                if let Some(t) = target {
                    let span = engine.find_function(t).map_err(|e| e.to_string())?;
                    let sigs = engine.compute_signatures_for(&span);
                    let code = engine
                        .decompile_function(&span, &sigs, &opts)
                        .map_err(|e| e.to_string())?;
                    std::fs::create_dir_all(&out_dir).map_err(|e| {
                        format!("failed to create directory `{}`: {e}", out_dir.display())
                    })?;
                    let raw_stem = if opts.lang == TargetLanguage::Cpp
                        && let Some(d) = demangle_symbol(&span.name)
                        && d.has_plain_cpp_ident()
                    {
                        d.qualified_name().replace("::", "_")
                    } else {
                        span.name.clone()
                    };
                    let fname = format!(
                        "{}.{}",
                        sanitize_file_stem(&raw_stem, "func"),
                        opts.lang.source_ext()
                    );
                    let dest = out_dir.join(fname);
                    std::fs::write(&dest, &code)
                        .map_err(|e| format!("failed to write `{}`: {e}", dest.display()))?;
                    eprintln!("Wrote 1 file to {}:\n  {}", out_dir.display(), dest.display());
                } else {
                    let stem = bin_path
                        .file_stem()
                        .and_then(|s| s.to_str())
                        .unwrap_or("reoxide_common");
                    let split_out = engine
                        .decompile_split(stem, show_all, &opts)
                        .map_err(|e| e.to_string())?;
                    let written = split_out.write_to_dir(&out_dir).map_err(|e| {
                        format!(
                            "failed to write split files to `{}`: {e}",
                            out_dir.display()
                        )
                    })?;
                    for w in &split_out.warnings {
                        eprintln!("warning: {w}");
                    }
                    eprintln!(
                        "Wrote {} file(s) to {}:",
                        written.len(),
                        out_dir.display()
                    );
                    for p in &written {
                        eprintln!("  {}", p.display());
                    }
                }
            } else {
                let code = if let Some(t) = target {
                    let span = engine.find_function(t).map_err(|e| e.to_string())?;
                    let sigs = engine.compute_signatures_for(&span);
                    engine
                        .decompile_function(&span, &sigs, &opts)
                        .map_err(|e| e.to_string())?
                } else {
                    engine
                        .decompile_all(show_all, &opts)
                        .map_err(|e| e.to_string())?
                };
                match output {
                    Some(file) => std::fs::write(file, &code)
                        .map_err(|e| format!("failed to write `{file}`: {e}"))?,
                    None => write!(out, "{code}")?,
                }
            }
        }
        other => {
            print_usage();
            return Err(format!("unknown command `{other}`").into());
        }
    }

    Ok(())
}

fn parse_cli_lang(val: &str) -> Result<Option<TargetLanguage>, String> {
    if val.eq_ignore_ascii_case("auto") {
        Ok(None)
    } else {
        TargetLanguage::from_str(val).map(Some)
    }
}
