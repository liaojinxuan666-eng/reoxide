# ReOxide

**ReOxide** is a zero-dependency, pure-Rust binary analysis, multi-architecture disassembler, and idiomatic C/C++ decompiler.

Unlike traditional disassemblers that stop at low-level register pseudocode, ReOxide focuses on recovering **clean, human-readable, recompilable C and C++ source code** using a modular compiler-style pipeline.

## Architecture

```
Binary (ELF32/64, PE32/PE32+/COFF, Mach-O 64/Fat — C / C++ / Rust / Go)
  │
  ▼  loader/       Binary headers, sections, symbols, relocations, PLT/GOT & IAT resolution,
  │                source language detection (C, C++, Rust, Go)
  │
  ▼  demangle/     Pure-Rust symbol demanglers: Itanium C++ (`_Z`), MSVC C++ (`?`),
  │                Rust v0 (`_R`) & legacy (`17h...E`), and Go receiver methods
  │
  ▼  arch/         Pure-Rust decoders & lifters for x86-64 (incl. SSE2 scalar float/double),
  │                AArch64 / ARM64e (incl. ARMv8.3/v8.5 PAC & BTI + scalar FP),
  │                and RISC-V 64 (RV64IMFD + 16-bit RVC incl. compressed FP)
  │
  ▼  cfg/          Basic blocks, Dominator & Post-Dominator trees, Natural Loop detection, Graphviz DOT
  │
  ▼  analysis/     Flag fusion, stack/frame & canary stripping, multi-arch jump-table switch recovery
  │                (x86-64/RV64 PIC32, ARM64 8/16-bit shifted tables, abs64), interprocedural signatures,
  │                per-definition expression propagation, liveness DCE, array/div/rem/.rodata float idioms,
  │                type inference, automatic struct/linked-list recovery, and global/rodata table recovery
  │
  ▼  structuring/  Region structuring (no unnecessary gotos), short-circuit &&/||, for-loop synthesis,
  │                -O2 guarded do-while -> while collapse, grouped switch-case recovery, return sinking
  │
  ▼  codegen/      Multi-language C / C++ emission (`--lang c|cpp|auto`), automatic `#include <...>`
                   inference (`<stdio.h>` / `<cstdio>`, etc.), C++ namespaces, overloads, `struct`
                   member methods & `nullptr`/`static_cast`/`reinterpret_cast`, multi-file `--split`
                   export (`.c`/`.h` and `.cpp`/`.hpp`), glibc `_FORTIFY_SOURCE` de-fortification
```

## Highlights (v0.3)

- **Multi-Format & Multi-Arch**: ELF32/64 (exec/shared/relocatable), PE32/PE32+/COFF, Mach-O 64/Fat (including Apple Silicon `arm64e`) across x86-64, AArch64, and RISC-V 64.
- **Multi-Language Analysis & C/C++ Output**: Automatically detects C, C++, Rust, and Go binaries; demangles Itanium C++, MSVC C++, Rust v0/legacy, and Go symbols with zero dependencies; decompiles to idiomatic C (`--lang c`) or C++ (`--lang cpp`, auto-selected for C++ binaries) with `<c*>` headers, `namespace` blocks, function overloads, class member methods (`this->...`, `const`), `nullptr`, and C++ casts.
- **Automatic `#include`, Prototypes & Multi-File `--split`**: Infers minimal canonical headers, rewrites glibc fortified calls (`__printf_chk` → `printf`, `__memcpy_chk` → `memcpy`), emits needed forward declarations, and splits binaries into per-function `.c`/`.cpp` files + a shared `.h`/`.hpp` (+ `globals.c`/`.cpp`) directly compilable with `gcc *.c` or `g++ *.cpp`.
- **ARM64e & ARMv8.3/v8.5 PAC + BTI**: Automatically detects `CPU_SUBTYPE_ARM64E` and ELF `.note.gnu.property` PAC/BTI flags; disassembles and transparently lifts `paciasp`/`pacibsp`/`autiasp`/`autibsp`/`retaa`/`retab`, `pacia`–`pacdzb`, `autia`–`autdzb`, `xpaci`/`xpacd`/`xpaclri`, `pacga`, `braa`/`brab`/`blraa`/`blrab`, `ldraa`/`ldrab`, and `bti` without polluting output.
- **Cross-Arch Scalar Floating-Point**: Full x86-64 SSE2 (including `sqrtsd`/`sqrtss`, `minsd`/`maxsd`, `andpd`→`fabs`, `xorpd`→`-x`), AArch64 scalar FP (`fadd`/`fmadd`/`fcmp`/`fcsel`/`fcvt`/`fmov`/`ldr d`/`fsqrt`/`fabs`), and RISC-V 64 RV64FD + RVC FP (`fld`/`fsd`/`fmadd.d`/`c.fld`/`c.fsd`), with IEEE-754 `.rodata`/`.sdata` constant decoding and ABI signature propagation.
- **Cross-Arch Jump-Table `switch` Recovery**: Recovers x86-64 & RV64 32-bit PIC tables (including `R_RISCV_ADD32`/`SUB32` relocations), ARM64/arm64e 8-bit/16-bit shifted tables, and absolute 64-bit tables with grouped fall-through cases (`case 6:\ncase 7:`).
- **Globals & `.rodata` Lookup Tables**: Recovers referenced `.data`/`.bss`/`.rodata` scalars, arrays, and compiler `CSWTCH` lookup tables into valid C/C++ definitions with sanitized identifiers and compound updates (`g_counter += g_lut[n];`).
- **Struct & Linked-List Recovery**: Automatically synthesizes ABI-aligned `typedef struct` / C++ `struct` definitions (including self-referential `Node` lists with `head != NULL` / `nullptr`, `head->val`, `head = head->next`) and deduplicates layouts across functions.
- **Recompilable C & C++ Output**: Verified by end-to-end `-O0` and `-O2` round-trip integration tests compiled directly with `gcc -std=c11 -Wall -Wextra -Werror` and `g++ -std=c++17 -Wall -Wextra -Werror`.

## Workspace Layout

- `crates/reoxide-core` — Reusable pure-Rust analysis & decompilation library (zero external crate dependencies)
- `crates/reoxide-cli` — Command-line frontend (`reoxide`)

## Building & Testing

```bash
cargo build --release
cargo test
```

## CLI Usage

```bash
# Inspect binary format, architecture, detected language, entry point, and summary
reoxide info <binary>

# List sections, symbols (demangled by default; pass --raw for mangled), or strings
reoxide sections <binary>
reoxide symbols  <binary> [--all] [--raw]
reoxide strings  <binary> [--min-len 4]

# Disassemble a function (accepts raw or demangled names like math::clamp_val)
reoxide disasm <binary> [func|0xaddr]

# Inspect optimized Medium-Level IR or export CFG to Graphviz DOT
reoxide ir  <binary> <func|0xaddr>
reoxide cfg <binary> <func|0xaddr> > graph.dot

# Decompile function(s) to clean, recompilable C or C++ (auto-detects language & #include <...>)
reoxide decompile <binary> [func|0xaddr] [--lang auto|c|cpp] [--all] [--headers] [--no-includes] [-o out.c]

# Split into per-function .c/.cpp files + shared .h/.hpp (+ globals) in the same directory (or -o <dir>)
reoxide decompile <binary> --split [--lang auto|c|cpp] [-o <dir>]
```
