use reoxide_core::arch::disassemble_range;
use reoxide_core::cfg::format_cfg_dot;
use reoxide_core::codegen::EmitOptions;
use reoxide_core::{sanitize_file_stem, Engine};
use std::env;
use std::path::{Path, PathBuf};
use std::process;

fn print_usage() {
    eprintln!(
        "\
ReOxide — Zero-Dependency Rust Disassembler & Idiomatic C Decompiler

USAGE:
    reoxide <COMMAND> <BINARY> [OPTIONS]

COMMANDS:
    info      <binary>                     Show binary format, arch, entry point, sections summary
    sections  <binary>                     List all sections with virtual addresses and permissions
    symbols   <binary> [--all]             List functions and symbols
    strings   <binary> [--min-len N]       Extract printable strings from read-only/data sections
    disasm    <binary> [func|0xaddr]       Disassemble a function (or all user functions)
    ir        <binary> <func|0xaddr>       Print optimized Medium-Level IR for a function
    cfg       <binary> <func|0xaddr>       Export Control Flow Graph in Graphviz DOT format
    decompile <binary> [func|0xaddr]       Decompile function(s) into clean idiomatic C code
              [--all] [--headers]          (auto-inserts the required #include <...> lines)
              [--no-includes] [-o out.c]
              [--split [-o dir]]           Split into per-function .c files + shared .h (+ globals.c)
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

    if let Err(msg) = run(&args) {
        eprintln!("error: {msg}");
        process::exit(1);
    }
}

fn run(args: &[String]) -> Result<(), String> {
    let cmd = args[0].as_str();
    if args.len() < 2 {
        print_usage();
        return Err("missing <BINARY> path".into());
    }
    let path = &args[1];
    let rest = &args[2..];

    let engine = Engine::from_file(path).map_err(|e| e.to_string())?;
    let img = &engine.image;

    match cmd {
        "info" => {
            println!("File:        {path}");
            println!("Format:      {}", img.format);
            println!("Arch:        {}", img.arch);
            if let Some(ref variant) = img.arch_variant {
                println!("Variant:     {variant}");
            }
            println!("Endianness:  {:?}", img.endian);
            println!("Entry Point: {:#x}", img.entry_point);
            println!("Image Base:  {:#x}", img.image_base);
            println!("Sections:    {}", img.sections.len());
            println!("Symbols:     {}", img.symbols.len());
            println!("Functions:   {}", img.functions(false).len());
        }
        "sections" => {
            println!(
                "{:<4} {:<24} {:<14} {:<10} {:<10} PERMS",
                "IDX", "NAME", "VADDR", "SIZE", "OFFSET"
            );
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
                println!(
                    "{:<4} {:<24} {:#012x}   {:#08x}   {:#08x}   {}",
                    s.index, s.name, s.vaddr, s.size, s.file_offset, perms
                );
            }
        }
        "symbols" => {
            let show_all = rest.iter().any(|a| a == "--all");
            if show_all {
                println!("{:<14} {:<10} {:<10} NAME", "ADDR", "SIZE", "KIND");
                for sym in &img.symbols {
                    println!(
                        "{:#012x}   {:#08x}   {:<10} {}",
                        sym.addr,
                        sym.size,
                        format!("{:?}", sym.kind),
                        sym.name
                    );
                }
            } else {
                println!("{:<14} {:<10} FUNCTION", "ADDR", "SIZE");
                for f in img.functions(false) {
                    println!("{:#012x}   {:#08x}   {}", f.addr, f.size, f.name);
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
                println!("{addr:#010x}: {text:?}");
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
                    println!();
                }
                println!("<{}> ({:#x}, {} bytes):", sp.name, sp.addr, sp.size);
                let insns =
                    disassemble_range(img, sp.addr, sp.size).map_err(|e| e.to_string())?;
                for insn in insns {
                    println!("  {}", insn.format_disasm());
                }
            }
        }
        "ir" => {
            let target = rest
                .first()
                .ok_or_else(|| "missing function name or address for `ir`".to_string())?;
            let span = engine.find_function(target).map_err(|e| e.to_string())?;
            let sigs = engine.compute_internal_signatures();
            let ir = engine
                .lift_and_analyze(&span, &sigs)
                .map_err(|e| e.to_string())?;
            print!("{}", ir.format_ir());
        }
        "cfg" => {
            let target = rest
                .first()
                .ok_or_else(|| "missing function name or address for `cfg`".to_string())?;
            let span = engine.find_function(target).map_err(|e| e.to_string())?;
            let sigs = engine.compute_internal_signatures();
            let ir = engine
                .lift_and_analyze(&span, &sigs)
                .map_err(|e| e.to_string())?;
            print!("{}", format_cfg_dot(&ir));
        }
        "decompile" => {
            let mut show_all = false;
            let mut split = false;
            let mut opts = EmitOptions::default();
            let mut output: Option<&str> = None;
            let mut target: Option<&str> = None;
            let mut it = rest.iter();
            while let Some(a) = it.next() {
                match a.as_str() {
                    "--all" => show_all = true,
                    "--split" => split = true,
                    "--headers" => opts.include_header_comment = true,
                    "--no-includes" => opts.emit_includes = false,
                    "-o" | "--output" => {
                        output = Some(
                            it.next()
                                .ok_or_else(|| format!("missing path after `{a}`"))?,
                        );
                    }
                    s if s.starts_with('-') => {
                        return Err(format!("unknown option `{s}` for `decompile`"));
                    }
                    s => target = Some(s),
                }
            }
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
                    let sigs = engine.compute_internal_signatures();
                    let code = engine
                        .decompile_function(&span, &sigs, &opts)
                        .map_err(|e| e.to_string())?;
                    std::fs::create_dir_all(&out_dir).map_err(|e| {
                        format!("failed to create directory `{}`: {e}", out_dir.display())
                    })?;
                    let fname = format!("{}.c", sanitize_file_stem(&span.name, "func"));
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
                    let sigs = engine.compute_internal_signatures();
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
                    None => print!("{code}"),
                }
            }
        }
        other => {
            print_usage();
            return Err(format!("unknown command `{other}`"));
        }
    }

    Ok(())
}
