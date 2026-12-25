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
