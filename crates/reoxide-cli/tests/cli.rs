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

