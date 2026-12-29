use std::path::PathBuf;
use std::process::Command;

fn temp_path(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join("reoxide_cli_tests");
    let _ = std::fs::create_dir_all(&dir);
    dir.join(name)
}

#[test]
fn cli_decompile_includes_no_includes_and_output_file() {
    let src = r#"
#include <stdio.h>
#include <string.h>

size_t str_len(const char *s) {
    return strlen(s);
}

int main(void) {
    printf("len=%zu\n", str_len("hello"));
    return 0;
}
"#;
    let src_path = temp_path("cli_sample.c");
    let bin_path = temp_path("cli_sample_bin");
    let out_c = temp_path("cli_sample_out.c");
    std::fs::write(&src_path, src).unwrap();

    let cc = Command::new("gcc")
        .args(["-O0", src_path.to_str().unwrap(), "-o", bin_path.to_str().unwrap()])
        .status()
        .expect("gcc must be available");
    assert!(cc.success());

    let reoxide = env!("CARGO_BIN_EXE_reoxide");

    // 1. Default decompile includes <stdio.h> and <string.h> automatically.
    let out = Command::new(reoxide)
        .args(["decompile", bin_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("#include <stdio.h>\n"), "{stdout}");
    assert!(stdout.contains("#include <string.h>\n"), "{stdout}");

    // 2. `--no-includes` suppresses `#include` directives.
    let out_no = Command::new(reoxide)
        .args(["decompile", bin_path.to_str().unwrap(), "--no-includes"])
        .output()
        .unwrap();
    assert!(out_no.status.success());
    let stdout_no = String::from_utf8_lossy(&out_no.stdout);
    assert!(!stdout_no.contains("#include"), "{stdout_no}");

    // 3. `-o <file>` writes decompiled C directly to disk.
    let out_file = Command::new(reoxide)
        .args([
            "decompile",
            bin_path.to_str().unwrap(),
            "-o",
            out_c.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(out_file.status.success());
    assert!(out_file.stdout.is_empty());
    let written = std::fs::read_to_string(&out_c).unwrap();
    assert_eq!(written, stdout);

    // 4. Single-function decompile only includes headers required by that function.
    let out_fn = Command::new(reoxide)
        .args(["decompile", bin_path.to_str().unwrap(), "str_len"])
        .output()
        .unwrap();
    assert!(out_fn.status.success());
    let fn_code = String::from_utf8_lossy(&out_fn.stdout);
    assert!(fn_code.starts_with("#include <string.h>\n\n"), "{fn_code}");
    assert!(!fn_code.contains("#include <stdio.h>"), "{fn_code}");
}

#[test]
fn cli_decompile_split_same_dir_and_custom_dir() {
    let src = r#"
#include <stdio.h>

static int g_val = 7;

void bump(int delta) {
    g_val += delta;
}

int read_val(void) {
    return g_val;
}

int main(void) {
    bump(5);
    printf("val=%d\n", read_val());
    return 0;
}
"#;
    let same_dir = temp_path("split_same_dir");
    let custom_dir = temp_path("split_custom_dir");
    let single_dir = temp_path("split_single_dir");
    for d in [&same_dir, &custom_dir, &single_dir] {
        let _ = std::fs::remove_dir_all(d);
        std::fs::create_dir_all(d).unwrap();
    }

    let src_path = temp_path("split_cli_src.c");
    let bin_path = same_dir.join("demo_app");
    std::fs::write(&src_path, src).unwrap();

    let cc = Command::new("gcc")
        .args(["-O0", src_path.to_str().unwrap(), "-o", bin_path.to_str().unwrap()])
        .status()
        .expect("gcc must be available");
    assert!(cc.success());

    let reoxide = env!("CARGO_BIN_EXE_reoxide");

    // 1. `--split` without `-o` writes multiple `.c` + `.h` files into the binary's own directory!
    let out_same = Command::new(reoxide)
        .args(["decompile", bin_path.to_str().unwrap(), "--split"])
        .output()
        .unwrap();
    assert!(
        out_same.status.success(),
        "{}",
        String::from_utf8_lossy(&out_same.stderr)
    );
    for expected in ["demo_app.h", "globals.c", "bump.c", "read_val.c", "main.c"] {
        assert!(
            same_dir.join(expected).is_file(),
            "expected `{expected}` in {}",
            same_dir.display()
        );
    }

    // Compile and link all `.c` files in `same_dir` and verify identical execution output!
    let c_files: Vec<String> = ["globals.c", "bump.c", "read_val.c", "main.c"]
        .iter()
        .map(|f| same_dir.join(f).to_string_lossy().into_owned())
        .collect();
    let rebuilt_bin = temp_path("split_cli_rebuilt");
    let link = Command::new("gcc")
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror"])
        .args(&c_files)
        .args(["-o", rebuilt_bin.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        link.status.success(),
        "CLI --split files failed to compile/link:\n{}",
        String::from_utf8_lossy(&link.stderr)
    );
    let orig_out = Command::new(&bin_path).output().unwrap();
    let rebuilt_out = Command::new(&rebuilt_bin).output().unwrap();
    assert_eq!(orig_out.stdout, rebuilt_out.stdout);

    // 2. `--split -o <dir>` writes all generated files into `<dir>`.
    let out_custom = Command::new(reoxide)
        .args([
            "decompile",
            bin_path.to_str().unwrap(),
            "--split",
            "-o",
            custom_dir.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(out_custom.status.success());
    for expected in ["demo_app.h", "globals.c", "bump.c", "read_val.c", "main.c"] {
        assert!(custom_dir.join(expected).is_file(), "missing {expected} in custom_dir");
    }

    // 3. `--split <func> -o <dir>` writes just that single function's `.c` file into `<dir>`.
    let out_single = Command::new(reoxide)
        .args([
            "decompile",
            bin_path.to_str().unwrap(),
            "bump",
            "--split",
            "-o",
            single_dir.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(out_single.status.success());
    assert!(single_dir.join("bump.c").is_file());
    assert!(!single_dir.join("main.c").exists());
}

#[test]
fn cli_multi_language_cpp_info_symbols_and_split() {
    let src = r#"
#include <cstdio>
namespace ns {
int triple(int x) { return x * 3; }
}
int main() {
    std::printf("%d\n", ns::triple(14));
    return 0;
}
"#;
    let src_path = temp_path("cli_cpp.cpp");
    let bin_path = temp_path("cli_cpp_bin");
    let split_dir = temp_path("cli_cpp_split");
    let _ = std::fs::remove_dir_all(&split_dir);
    std::fs::write(&src_path, src).unwrap();

    let gxx = Command::new("g++")
        .args([
            "-O0",
            "-fno-exceptions",
            src_path.to_str().unwrap(),
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .status()
        .expect("g++ must be available");
    assert!(gxx.success());

    let reoxide = env!("CARGO_BIN_EXE_reoxide");

    // 1. `info` reports detected `Language:    C++`.
    let info = Command::new(reoxide)
        .args(["info", bin_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(info.status.success());
    assert!(String::from_utf8_lossy(&info.stdout).contains("Language:    C++"));

    // 2. `symbols` demangles by default; `--raw` preserves mangled names.
    let syms = Command::new(reoxide)
        .args(["symbols", bin_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(String::from_utf8_lossy(&syms.stdout).contains("ns::triple(int)"));

    let raw_syms = Command::new(reoxide)
        .args(["symbols", bin_path.to_str().unwrap(), "--raw"])
        .output()
        .unwrap();
    assert!(String::from_utf8_lossy(&raw_syms.stdout).contains("_ZN2ns6tripleEi"));

    // 3. `decompile` auto-selects C++ (`<cstdio>`, `namespace ns`), while `--lang c` emits C (`<stdio.h>`).
    let dec_auto = Command::new(reoxide)
        .args(["decompile", bin_path.to_str().unwrap()])
        .output()
        .unwrap();
    let auto_s = String::from_utf8_lossy(&dec_auto.stdout);
    assert!(auto_s.contains("#include <cstdio>\n"), "{auto_s}");
    assert!(auto_s.contains("namespace ns"), "{auto_s}");

    let dec_c = Command::new(reoxide)
        .args(["decompile", bin_path.to_str().unwrap(), "--lang", "c"])
        .output()
        .unwrap();
    let c_s = String::from_utf8_lossy(&dec_c.stdout);
    assert!(c_s.contains("#include <stdio.h>\n"), "{c_s}");
    assert!(!c_s.contains("namespace ns"), "{c_s}");

    // 4. `--split` on a C++ binary generates `.hpp` + `.cpp` files that compile & link with g++.
    let split = Command::new(reoxide)
        .args([
            "decompile",
            bin_path.to_str().unwrap(),
            "--split",
            "-o",
            split_dir.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(split.status.success(), "{}", String::from_utf8_lossy(&split.stderr));
    assert!(split_dir.join("cli_cpp_bin.hpp").is_file());
    assert!(split_dir.join("ns_triple.cpp").is_file());
    assert!(split_dir.join("main.cpp").is_file());

    let rebuilt = temp_path("cli_cpp_split_rebuilt");
    let link = Command::new("g++")
        .args([
            "-std=c++17",
            "-Wall",
            "-Wextra",
            "-Werror",
            split_dir.join("ns_triple.cpp").to_str().unwrap(),
            split_dir.join("main.cpp").to_str().unwrap(),
            "-o",
            rebuilt.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(link.status.success(), "{}", String::from_utf8_lossy(&link.stderr));
    assert_eq!(
        Command::new(&bin_path).output().unwrap().stdout,
        Command::new(&rebuilt).output().unwrap().stdout
    );
}

#[test]
fn cli_broken_pipe_exits_cleanly() {
    use std::io::{BufRead, BufReader};
    use std::process::Stdio;

    // Inspect the `reoxide` binary itself (many symbols) and close stdout after reading 1 line.
    let reoxide = env!("CARGO_BIN_EXE_reoxide");
    let mut child = Command::new(reoxide)
        .args(["symbols", reoxide, "--all"])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();

    let mut first_line = String::new();
    {
        let stdout = child.stdout.take().unwrap();
        let mut reader = BufReader::new(stdout);
        reader.read_line(&mut first_line).unwrap();
        // Dropping `reader` / `stdout` closes the pipe early -> triggers EPIPE in child.
    }
    assert!(first_line.contains("ADDR"), "got: {first_line:?}");

    let out = child.wait_with_output().unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "expected clean exit on BrokenPipe, got {:?}, stderr: {stderr}",
        out.status
    );
    assert!(
        !stderr.contains("panicked") && !stderr.contains("Broken pipe"),
        "unexpected panic on stderr: {stderr}"
    );
}
