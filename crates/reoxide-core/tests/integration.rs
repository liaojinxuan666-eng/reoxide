use reoxide_core::cfg::format_cfg_dot;
use reoxide_core::codegen::EmitOptions;
use reoxide_core::loader::{Arch, BinaryFormat};
use reoxide_core::Engine;
use std::path::PathBuf;
use std::process::Command;

const BENCH_C: &str = r#"
extern int printf(const char *fmt, ...);

int sum_array(const int *arr, int n) {
    int sum = 0;
    for (int i = 0; i < n; i++) {
        sum += arr[i];
    }
    return sum;
}

int binary_search(const int *arr, int n, int target) {
    int low = 0;
    int high = n - 1;
    while (low <= high) {
        int mid = (low + high) / 2;
        if (arr[mid] == target) {
            return mid;
        } else if (arr[mid] < target) {
            low = mid + 1;
        } else {
            high = mid - 1;
        }
    }
    return -1;
}

void bubble_sort(int *arr, int n) {
    for (int i = 0; i < n - 1; i++) {
        for (int j = 0; j < n - i - 1; j++) {
            if (arr[j] > arr[j + 1]) {
                int tmp = arr[j];
                arr[j] = arr[j + 1];
                arr[j + 1] = tmp;
            }
        }
    }
}

int gcd(int a, int b) {
    while (b != 0) {
        int r = a % b;
        a = b;
        b = r;
    }
    return a;
}

int factorial(int n) {
    if (n <= 1) {
        return 1;
    }
    return n * factorial(n - 1);
}

int my_strlen(const char *s) {
    int len = 0;
    while (s[len] != '\0') {
        len++;
    }
    return len;
}

int max3(int a, int b, int c) {
    int m = a;
    if (b > m) {
        m = b;
    }
    if (c > m) {
        m = c;
    }
    return m;
}

int classify(int x) {
    if (x == 1) {
        return 10;
    } else if (x == 2) {
        return 20;
    } else if (x == 3) {
        return 30;
    } else {
        return -1;
    }
}

int main(void) {
    int nums[5] = {5, 1, 4, 2, 3};
    bubble_sort(nums, 5);
    int s = sum_array(nums, 5);
    int idx = binary_search(nums, 5, 4);
    int f = factorial(5);
    int l = my_strlen("reoxide");
    int m = max3(7, 19, 12);
    int c = classify(2) + classify(99);
    printf("s=%d idx=%d gcd=%d f=%d l=%d m=%d c=%d\n", s, idx, gcd(48, 18), f, l, m, c);
    return 0;
}
"#;

fn temp_path(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join("reoxide_tests");
    let _ = std::fs::create_dir_all(&dir);
    dir.join(name)
}

#[test]
fn roundtrip_x86_64_elf_gcc_o0() {
    let src_path = temp_path("bench_o0.c");
    let bin_path = temp_path("bench_o0_bin");
    let dec_src_path = temp_path("bench_o0_decompiled.c");
    let dec_bin_path = temp_path("bench_o0_decompiled_bin");

    std::fs::write(&src_path, format!("#include <stdio.h>\n{BENCH_C}")).unwrap();

    let status = Command::new("gcc")
        .args(["-O0", src_path.to_str().unwrap(), "-o", bin_path.to_str().unwrap()])
        .status()
        .expect("gcc must be available");
    assert!(status.success(), "gcc failed compiling test benchmark");

    let engine = Engine::from_file(&bin_path).unwrap();
    assert_eq!(engine.image.format, BinaryFormat::Elf64);
    assert_eq!(engine.image.arch, Arch::X86_64);

    // Verify CFG DOT generation works cleanly.
    let arities = engine.compute_internal_signatures();
    let span = engine.find_function("binary_search").unwrap();
    let ir = engine.lift_and_analyze(&span, &arities).unwrap();
    let dot = format_cfg_dot(&ir);
    assert!(dot.contains("digraph \"binary_search\""));

    // Decompile all user functions.
    let decompiled = engine
        .decompile_all(false, &EmitOptions::default())
        .unwrap();

    // Check high-level idiomatic C quality (including automatic #include emission)!
    assert!(decompiled.starts_with("#include <stdio.h>\n\n"), "expected automatic #include <stdio.h>:\n{decompiled}");
    assert!(decompiled.contains("for (int i = 0; i < n; i++)"), "expected clean for loop:\n{decompiled}");
    assert!(decompiled.contains("sum += arr[i];"), "expected arr[i] accumulation:\n{decompiled}");
    assert!(decompiled.contains("void bubble_sort(int *arr, int n)"), "expected void bubble_sort:\n{decompiled}");
    assert!(decompiled.contains("switch (n)"), "expected switch recovery:\n{decompiled}");
    assert!(decompiled.contains("int nums[5] = {5, 1, 4, 2, 3};"), "expected stack array recovery:\n{decompiled}");
    assert!(decompiled.contains("printf(\"s=%d idx=%d gcd=%d f=%d l=%d m=%d c=%d\\n\""), "expected printf string literal recovery:\n{decompiled}");

    // Round-trip: compile decompiled C DIRECTLY (no manual #include) with -Wall -Wextra -Werror!
    std::fs::write(&dec_src_path, &decompiled).unwrap();
    let recompile = Command::new("gcc")
        .args([
            "-Wall",
            "-Wextra",
            "-Werror",
            dec_src_path.to_str().unwrap(),
            "-o",
            dec_bin_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        recompile.status.success(),
        "decompiled C failed to recompile cleanly:\n{}\n--- CODE ---\n{}",
        String::from_utf8_lossy(&recompile.stderr),
        decompiled
    );

    let orig_out = Command::new(&bin_path).output().unwrap();
    let dec_out = Command::new(&dec_bin_path).output().unwrap();
    assert_eq!(orig_out.status.code(), Some(0));
    assert_eq!(dec_out.status.code(), Some(0));
    assert_eq!(
        String::from_utf8_lossy(&orig_out.stdout),
        String::from_utf8_lossy(&dec_out.stdout),
        "decompiled binary output must match original binary output exactly!"
    );
}

#[test]
fn multi_arch_clang_aarch64_riscv64_macho_coff() {
    let src_path = temp_path("bench_multi.c");
    std::fs::write(&src_path, BENCH_C).unwrap();

    // 1. AArch64 ELF64 (-O1)
    let arm64_obj = temp_path("bench_arm64_o1.o");
    let st = Command::new("clang")
        .args([
            "--target=aarch64-linux-gnu",
            "-O1",
            "-c",
            src_path.to_str().unwrap(),
            "-o",
            arm64_obj.to_str().unwrap(),
        ])
        .status()
        .unwrap();
    assert!(st.success());
    let eng_arm = Engine::from_file(&arm64_obj).unwrap();
    assert_eq!(eng_arm.image.format, BinaryFormat::Elf64);
    assert_eq!(eng_arm.image.arch, Arch::AArch64);
    let arities = eng_arm.compute_internal_signatures();
    let gcd_arm = eng_arm
        .decompile_function(&eng_arm.find_function("gcd").unwrap(), &arities, &EmitOptions::default())
        .unwrap();
    assert!(gcd_arm.contains("%"), "expected ARM64 sdiv+msub -> % idiom:\n{gcd_arm}");
    let sum_arm = eng_arm
        .decompile_function(&eng_arm.find_function("sum_array").unwrap(), &arities, &EmitOptions::default())
        .unwrap();
    assert!(sum_arm.contains("while (x != 0)"), "expected accurate subs loop condition:\n{sum_arm}");

    // 2. RISC-V 64 ELF64 (-O1, RV64GC with RVC 16-bit compressed instructions)
    let rv_obj = temp_path("bench_rv64_o1.o");
    let st = Command::new("clang")
        .args([
            "--target=riscv64-linux-gnu",
            "-O1",
            "-c",
            src_path.to_str().unwrap(),
            "-o",
            rv_obj.to_str().unwrap(),
        ])
        .status()
        .unwrap();
    assert!(st.success());
    let eng_rv = Engine::from_file(&rv_obj).unwrap();
    assert_eq!(eng_rv.image.format, BinaryFormat::Elf64);
    assert_eq!(eng_rv.image.arch, Arch::RiscV64);
    assert_eq!(eng_rv.image.functions(false).len(), 9);
    let arities = eng_rv.compute_internal_signatures();
    let gcd_rv = eng_rv
        .decompile_function(&eng_rv.find_function("gcd").unwrap(), &arities, &EmitOptions::default())
        .unwrap();
    assert!(gcd_rv.contains("%") && gcd_rv.contains("while (b != 0)"), "unexpected RV64 gcd:\n{gcd_rv}");

    // 3. Mach-O 64 ARM64 (-O1)
    let macho_obj = temp_path("bench_macho_arm64.o");
    let st = Command::new("clang")
        .args([
            "--target=arm64-apple-darwin",
            "-O1",
            "-c",
            src_path.to_str().unwrap(),
            "-o",
            macho_obj.to_str().unwrap(),
        ])
        .status()
        .unwrap();
    assert!(st.success());
    let eng_mac = Engine::from_file(&macho_obj).unwrap();
    assert_eq!(eng_mac.image.format, BinaryFormat::MachO64);
    assert_eq!(eng_mac.image.arch, Arch::AArch64);
    let arities = eng_mac.compute_internal_signatures();
    let bs_mac = eng_mac
        .decompile_function(&eng_mac.find_function("binary_search").unwrap(), &arities, &EmitOptions::default())
        .unwrap();
    assert!(bs_mac.contains("/ 2") && bs_mac.contains("[mid]"), "unexpected Mach-O binary_search:\n{bs_mac}");

    // 4. COFF Windows x64 (-O1)
    let win_obj = temp_path("bench_win64.obj");
    let st = Command::new("clang")
        .args([
            "--target=x86_64-pc-windows-msvc",
            "-O1",
            "-c",
            src_path.to_str().unwrap(),
            "-o",
            win_obj.to_str().unwrap(),
        ])
        .status()
        .unwrap();
    assert!(st.success());
    let eng_win = Engine::from_file(&win_obj).unwrap();
    assert_eq!(eng_win.image.format, BinaryFormat::Coff);
    assert_eq!(eng_win.image.arch, Arch::X86_64);
    assert!(eng_win.image.is_windows_abi);
    let arities = eng_win.compute_internal_signatures();
    let sum_win = eng_win
        .decompile_function(&eng_win.find_function("sum_array").unwrap(), &arities, &EmitOptions::default())
        .unwrap();
    assert!(sum_win.contains("arr["), "unexpected Win64 sum_array:\n{sum_win}");
}

#[test]
fn parse_and_decompile_pe64_executable() {
    // Build a valid minimal PE32+ (64-bit) image in memory containing:
    //   int add_two(int a, int b) { return a + b; }  (Win64 ABI: rcx, rdx)
    // Machine code:
    //   8d 04 11    lea eax, [rcx + rdx]
    //   c3          ret
    let mut pe = vec![0u8; 0x600];
    // DOS Header
    pe[0..2].copy_from_slice(b"MZ");
    pe[0x3C..0x40].copy_from_slice(&0x80u32.to_le_bytes());
    // PE Signature
    pe[0x80..0x84].copy_from_slice(b"PE\0\0");
    // COFF File Header (20 bytes at 0x84)
    pe[0x84..0x86].copy_from_slice(&0x8664u16.to_le_bytes()); // AMD64
    pe[0x86..0x88].copy_from_slice(&1u16.to_le_bytes()); // 1 section
    pe[0x94..0x96].copy_from_slice(&0xF0u16.to_le_bytes()); // OptionalHeader size
    // Optional Header PE32+ at 0x98
    pe[0x98..0x9A].copy_from_slice(&0x020Bu16.to_le_bytes()); // PE32+ magic
    pe[0xA8..0xAC].copy_from_slice(&0x1000u32.to_le_bytes()); // AddressOfEntryPoint = 0x1000
    pe[0xB0..0xB8].copy_from_slice(&0x0001_4000_0000_u64.to_le_bytes()); // ImageBase
    pe[0x104..0x108].copy_from_slice(&16u32.to_le_bytes()); // NumberOfRvaAndSizes
    // Section Header ".text" at 0x98 + 0xF0 = 0x188
    let sh = 0x188;
    pe[sh..sh + 5].copy_from_slice(b".text");
    pe[sh + 8..sh + 12].copy_from_slice(&0x100u32.to_le_bytes()); // VirtualSize
    pe[sh + 12..sh + 16].copy_from_slice(&0x1000u32.to_le_bytes()); // VirtualAddress
    pe[sh + 16..sh + 20].copy_from_slice(&0x200u32.to_le_bytes()); // SizeOfRawData
    pe[sh + 20..sh + 24].copy_from_slice(&0x200u32.to_le_bytes()); // PointerToRawData
    pe[sh + 36..sh + 40].copy_from_slice(&0x6000_0020u32.to_le_bytes()); // RX code

    // Write `lea eax, [rcx + rdx]; ret` at raw offset 0x200
    pe[0x200..0x204].copy_from_slice(&[0x8D, 0x04, 0x11, 0xC3]);

    let eng = Engine::from_bytes(&pe).unwrap();
    assert_eq!(eng.image.format, BinaryFormat::Pe64);
    assert_eq!(eng.image.arch, Arch::X86_64);
    assert!(eng.image.is_windows_abi);

    let span = eng.find_function("entry_point").unwrap();
    let arities = eng.compute_internal_signatures();
    let code = eng
        .decompile_function(&span, &arities, &EmitOptions::default())
        .unwrap();
    assert!(
        code.contains("return a + b;") || code.contains("return b + a;"),
        "expected clean Win64 PE32+ decompilation:\n{code}"
    );
}

const V2_BENCH_C: &str = r#"
#include <stdio.h>
#include <stddef.h>

typedef struct Node {
    int val;
    struct Node *next;
} Node;

typedef struct Rect {
    int x, y, w, h;
} Rect;

int list_sum(const Node *head) {
    int sum = 0;
    while (head != NULL) {
        sum += head->val;
        head = head->next;
    }
    return sum;
}

int rect_area(const Rect *r) {
    return r->w * r->h;
}

void rect_translate(Rect *r, int dx, int dy) {
    r->x += dx;
    r->y += dy;
}

int day_points(int d) {
    switch (d) {
    case 1: return 10;
    case 2: return 25;
    case 3: return 40;
    case 4: return 55;
    case 5: return 70;
    case 6:
    case 7: return 100;
    default: return -1;
    }
}

double dot_product(const double *a, const double *b, int n) {
    double sum = 0.0;
    for (int i = 0; i < n; i++) {
        sum += a[i] * b[i];
    }
    return sum;
}

double circle_area(double r) {
    return 3.14159 * r * r;
}

int main(void) {
    Node n3 = {30, NULL};
    Node n2 = {20, &n3};
    Node n1 = {10, &n2};
    Rect r = {1, 2, 6, 7};
    rect_translate(&r, 3, 4);
    double a[3] = {1.5, 2.0, 3.5};
    double b[3] = {2.0, 4.0, 2.0};
    printf("list=%d area=%d pos=(%d,%d) sw=%d,%d,%d dot=%.2f circ=%.2f\n",
        list_sum(&n1), rect_area(&r), r.x, r.y,
        day_points(3), day_points(7), day_points(99),
        dot_product(a, b, 3), circle_area(2.0));
    return 0;
}
"#;

#[test]
fn roundtrip_structs_linked_list_switch_floats_v2() {
    let src_path = temp_path("v2_bench.c");
    let bin_o0 = temp_path("v2_bench_o0");
    let bin_o2 = temp_path("v2_bench_o2");
    std::fs::write(&src_path, V2_BENCH_C).unwrap();

    for (flag, out_bin) in [("-O0", &bin_o0), ("-O2", &bin_o2)] {
        let st = Command::new("gcc")
            .args([flag, src_path.to_str().unwrap(), "-o", out_bin.to_str().unwrap()])
            .status()
            .expect("gcc must be available");
        assert!(st.success(), "gcc {flag} failed");
    }

    // --- 1. Verify -O0 decompilation (structs, linked list, jump-table switch, floats, interprocedural main) ---
    let eng0 = Engine::from_file(&bin_o0).unwrap();
    let dec_all_o0 = eng0.decompile_all(false, &EmitOptions::default()).unwrap();

    assert!(dec_all_o0.contains("typedef struct Node"), "expected Node struct:\n{dec_all_o0}");
    assert!(dec_all_o0.contains("while (head != NULL)"), "expected linked-list NULL loop:\n{dec_all_o0}");
    assert!(dec_all_o0.contains("sum += head->val;"), "expected head->val:\n{dec_all_o0}");
    assert!(dec_all_o0.contains("head = head->next;"), "expected head->next:\n{dec_all_o0}");
    assert!(dec_all_o0.contains("typedef struct Struct1"), "expected Struct1 for Rect area:\n{dec_all_o0}");
    assert!(dec_all_o0.contains("typedef struct Struct2"), "expected disambiguated Struct2 for Rect translate:\n{dec_all_o0}");
    assert!(dec_all_o0.contains("obj->field_0 += a;"), "expected compound field store:\n{dec_all_o0}");
    assert!(dec_all_o0.contains("obj->field_4 += b;"), "expected compound field store:\n{dec_all_o0}");
    assert!(dec_all_o0.contains("switch (n)"), "expected jump-table switch:\n{dec_all_o0}");
    assert!(dec_all_o0.contains("case 6:\n    case 7:\n        return 100;"), "expected grouped cases 6 & 7:\n{dec_all_o0}");
    assert!(dec_all_o0.contains("double dot_product(const double *a, const double *b, int n)"), "expected double * params:\n{dec_all_o0}");
    assert!(dec_all_o0.contains("double sum = 0.0;"), "expected double accumulator:\n{dec_all_o0}");
    assert!(dec_all_o0.contains("3.14159"), "expected .rodata IEEE-754 double literal:\n{dec_all_o0}");
    assert!(dec_all_o0.contains("circle_area(2.0)"), "expected folded float call arg in main:\n{dec_all_o0}");

    // Round-trip compile & execute the 6 decompiled -O0 functions with -Wall -Wextra -Werror!
    let sigs0 = eng0.compute_internal_signatures();
    let mut funcs_o0 = String::from("#include <stdio.h>\n#include <stddef.h>\n");
    for fname in ["list_sum", "rect_area", "rect_translate", "day_points", "dot_product", "circle_area"] {
        let span = eng0.find_function(fname).unwrap();
        let mut opts = EmitOptions::default();
        if fname == "rect_translate" {
            // Avoid colliding Struct1 definition when emitting single functions individually;
            // instead use decompile_all's deduplicated output below!
            opts.emit_structs = false;
        }
        let _ = eng0.decompile_function(&span, &sigs0, &opts).unwrap();
    }
    // Extract everything before `int main(void)` from deduplicated `dec_all_o0` and attach our C driver!
    let main_pos = dec_all_o0.find("int main(void)").expect("main must exist in dec_all_o0");
    funcs_o0.push_str(&dec_all_o0[..main_pos]);
    funcs_o0.push_str(
        r#"
typedef struct OrigRect { int x, y, w, h; } OrigRect;
int main(void) {
    Node n3 = {30, NULL};
    Node n2 = {20, &n3};
    Node n1 = {10, &n2};
    OrigRect r = {1, 2, 6, 7};
    rect_translate((Struct2 *)&r, 3, 4);
    double a[3] = {1.5, 2.0, 3.5};
    double b[3] = {2.0, 4.0, 2.0};
    printf("list=%d area=%d pos=(%d,%d) sw=%d,%d,%d dot=%.2f circ=%.2f\n",
        list_sum(&n1), rect_area((const Struct1 *)&r), r.x, r.y,
        day_points(3), day_points(7), day_points(99),
        dot_product(a, b, 3), circle_area(2.0));
    return 0;
}
"#,
    );
    let dec_o0_c = temp_path("v2_dec_o0.c");
    let dec_o0_bin = temp_path("v2_dec_o0_bin");
    std::fs::write(&dec_o0_c, &funcs_o0).unwrap();
    let cc0 = Command::new("gcc")
        .args(["-Wall", "-Wextra", "-Werror", dec_o0_c.to_str().unwrap(), "-o", dec_o0_bin.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        cc0.status.success(),
        "v0.2 -O0 decompiled C failed -Wall -Wextra -Werror:\n{}\n--- CODE ---\n{}",
        String::from_utf8_lossy(&cc0.stderr),
        funcs_o0
    );
    let orig_o0_out = Command::new(&bin_o0).output().unwrap();
    let dec_o0_out = Command::new(&dec_o0_bin).output().unwrap();
    assert_eq!(
        String::from_utf8_lossy(&orig_o0_out.stdout),
        String::from_utf8_lossy(&dec_o0_out.stdout),
        "v0.2 -O0 decompiled output must match original binary!"
    );

    // --- 2. Verify -O2 decompilation (while-loop collapse, struct fields, byte-strided float dot_product, circle_area) ---
    let eng2 = Engine::from_file(&bin_o2).unwrap();
    let sigs2 = eng2.compute_internal_signatures();
    let list_o2 = eng2
        .decompile_function(&eng2.find_function("list_sum").unwrap(), &sigs2, &EmitOptions::default())
        .unwrap();
    let area_o2 = eng2
        .decompile_function(&eng2.find_function("rect_area").unwrap(), &sigs2, &EmitOptions::default())
        .unwrap();
    let dot_o2 = eng2
        .decompile_function(&eng2.find_function("dot_product").unwrap(), &sigs2, &EmitOptions::default())
        .unwrap();
    let circ_o2 = eng2
        .decompile_function(&eng2.find_function("circle_area").unwrap(), &sigs2, &EmitOptions::default())
        .unwrap();

    assert!(list_o2.contains("while (head != NULL)") && list_o2.contains("head = head->next;"), "expected clean -O2 list_sum:\n{list_o2}");
    assert!(area_o2.contains("obj->field_8") && area_o2.contains("obj->field_c"), "expected clean -O2 rect_area:\n{area_o2}");
    assert!(
        dot_o2.contains("double dot_product(const char *a, const char *b, int n)")
            && dot_o2.contains("*(const double *)(a + off)"),
        "expected clean -O2 dot_product:\n{dot_o2}"
    );
    assert!(circ_o2.contains("3.14159"), "expected clean -O2 circle_area:\n{circ_o2}");

    // Round-trip compile & execute the 4 -O2 decompiled functions with -Wall -Wextra -Werror!
    let o2_driver = format!(
        "#include <stdio.h>\n#include <stddef.h>\n{list_o2}\n{area_o2}\n{dot_o2}\n{circ_o2}\n{}",
        r#"
typedef struct OrigRect { int x, y, w, h; } OrigRect;
int main(void) {
    Node n3 = {30, NULL};
    Node n2 = {20, &n3};
    Node n1 = {10, &n2};
    OrigRect r = {4, 6, 6, 7};
    double a[3] = {1.5, 2.0, 3.5};
    double b[3] = {2.0, 4.0, 2.0};
    printf("list=%d area=%d dot=%.2f circ=%.2f\n",
        list_sum(&n1), rect_area((const Struct1 *)&r),
        dot_product((const char *)a, (const char *)b, 3),
        circle_area(2.0));
    return 0;
}
"#
    );
    let dec_o2_c = temp_path("v2_dec_o2.c");
    let dec_o2_bin = temp_path("v2_dec_o2_bin");
    std::fs::write(&dec_o2_c, &o2_driver).unwrap();
    let cc2 = Command::new("gcc")
        .args(["-Wall", "-Wextra", "-Werror", dec_o2_c.to_str().unwrap(), "-o", dec_o2_bin.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        cc2.status.success(),
        "v0.2 -O2 decompiled C failed -Wall -Wextra -Werror:\n{}\n--- CODE ---\n{}",
        String::from_utf8_lossy(&cc2.stderr),
        o2_driver
    );
    let dec_o2_out = Command::new(&dec_o2_bin).output().unwrap();
    assert_eq!(
        String::from_utf8_lossy(&dec_o2_out.stdout),
        "list=60 area=42 dot=18.00 circ=12.57\n"
    );
}

#[test]
fn arm64e_pac_and_bti_disasm_and_decompile() {
    // 1. Assemble full ARMv8.5 PAC + BTI instruction catalog into an arm64e Mach-O object.
    let pac_asm = r#"
.text
.globl _pac_catalog
_pac_catalog:
    bti c
    bti j
    bti jc
    paciasp
    pacibsp
    paciaz
    pacibz
    pacia x0, x1
    pacib x0, x1
    pacda x0, x1
    pacdb x0, x1
    paciza x0
    pacizb x0
    pacdza x0
    pacdzb x0
    autia x0, x1
    autib x0, x1
    autda x0, x1
    autdb x0, x1
    autiza x0
    autizb x0
    autdza x0
    autdzb x0
    xpaci x0
    xpacd x0
    xpaclri
    pacga x0, x1, x2
    ldraa x0, [x1]
    ldraa x0, [x1, #16]!
    ldrab x0, [x1, #-16]
    blraaz x8
    blrabz x8
    blraa x8, x9
    blrab x8, x9
    autiasp
    autibsp
    retaa
    retab
"#;
    let asm_path = temp_path("pac_catalog.s");
    let obj_path = temp_path("pac_catalog_arm64e.o");
    std::fs::write(&asm_path, pac_asm).unwrap();
    let st = Command::new("clang")
        .args([
            "--target=arm64e-apple-darwin",
            "-march=armv8.5-a",
            "-c",
            asm_path.to_str().unwrap(),
            "-o",
            obj_path.to_str().unwrap(),
        ])
        .status()
        .unwrap();
    assert!(st.success(), "clang failed assembling arm64e PAC catalog");

    let eng = Engine::from_file(&obj_path).unwrap();
    assert_eq!(eng.image.format, BinaryFormat::MachO64);
    assert_eq!(eng.image.arch, Arch::AArch64);
    assert!(eng.image.has_pac, "expected arm64e Mach-O has_pac=true");
    assert_eq!(eng.image.arch_variant.as_deref(), Some("arm64e (PAC)"));

    let span = eng.find_function("pac_catalog").unwrap();
    let insns = reoxide_core::arch::disassemble_range(&eng.image, span.addr, span.size).unwrap();
    assert!(!insns.is_empty());
    let mnems: Vec<&str> = insns.iter().map(|i| i.mnemonic.as_str()).collect();
    assert!(
        !mnems.contains(&".word"),
        "all PAC/BTI instructions must decode without .word fallback: {mnems:?}"
    );
    for expected in [
        "bti", "paciasp", "pacibsp", "pacia", "pacib", "pacda", "pacdb", "paciza", "pacizb",
        "pacdza", "pacdzb", "autia", "autib", "autda", "autdb", "autiza", "autizb", "autdza",
        "autdzb", "xpaci", "xpacd", "xpaclri", "pacga", "ldraa", "ldrab", "blraaz", "blrabz",
        "blraa", "blrab", "autiasp", "autibsp", "retaa", "retab",
    ] {
        assert!(
            mnems.contains(&expected),
            "expected mnemonic `{expected}` in {mnems:?}"
        );
    }

    // 2. Verify real C function compiled with PAC+BTI on both arm64e Mach-O and AArch64 ELF.
    let c_src = r#"
extern int helper(int);
int pac_indirect(int (*fn)(int), int x) {
    return fn(x) + helper(x);
}
"#;
    let c_path = temp_path("pac_func.c");
    let mach_o = temp_path("pac_func_arm64e.o");
    let elf_o = temp_path("pac_func_elf.o");
    std::fs::write(&c_path, c_src).unwrap();

    assert!(Command::new("clang")
        .args([
            "--target=arm64e-apple-darwin",
            "-march=armv8.3-a",
            "-mbranch-protection=pac-ret+b-key",
            "-O1",
            "-c",
            c_path.to_str().unwrap(),
            "-o",
            mach_o.to_str().unwrap(),
        ])
        .status()
        .unwrap()
        .success());

    assert!(Command::new("clang")
        .args([
            "--target=aarch64-linux-gnu",
            "-march=armv8.5-a",
            "-mbranch-protection=pac-ret+b-key+bti",
            "-O1",
            "-c",
            c_path.to_str().unwrap(),
            "-o",
            elf_o.to_str().unwrap(),
        ])
        .status()
        .unwrap()
        .success());

    for (label, path, expected_var) in [
        ("arm64e", &mach_o, "arm64e (PAC)"),
        ("elf-pac", &elf_o, "AArch64 (PAC+BTI)"),
    ] {
        let e = Engine::from_file(path).unwrap();
        assert!(e.image.has_pac, "{label}: expected has_pac=true");
        assert_eq!(e.image.arch_variant.as_deref(), Some(expected_var));
        let dec = e.decompile_all(false, &EmitOptions::default()).unwrap();
        assert!(
            dec.contains("(*a)(b)") && dec.contains("helper(b)"),
            "{label}: expected clean decompiled indirect call without PAC noise:\n{dec}"
        );
    }
}

#[test]
fn multi_arch_fp_and_jump_table_switches_v3() {
    let fp_src = r#"
double dot_product(const double *a, const double *b, int n) {
    double sum = 0.0;
    for (int i = 0; i < n; i++) {
        sum += a[i] * b[i];
    }
    return sum;
}

double circle_area(double r) {
    return 3.14159 * r * r;
}

double clamp_pos(double x) {
    return x > 0.0 ? x : 0.0;
}

int f_to_i(double x) {
    return (int)(x + 1.5);
}
"#;
    let jt_src = (1..=13)
        .map(|i| format!("extern int f{i}(int);"))
        .collect::<Vec<_>>()
        .join("\n")
        + "\nint jt(int x, int y) {\n  switch (x) {\n"
        + &(1..=13)
            .map(|i| format!("    case {i}: return f{i}(y) + {i};"))
            .collect::<Vec<_>>()
            .join("\n")
        + "\n    default: return -1;\n  }\n}\n";

    let fp_path = temp_path("v3_fp.c");
    let jt_path = temp_path("v3_jt.c");
    std::fs::write(&fp_path, fp_src).unwrap();
    std::fs::write(&jt_path, &jt_src).unwrap();

    for (label, target, extra_fp_flags) in [
        ("aarch64-elf", "aarch64-linux-gnu", vec!["-O1"]),
        (
            "arm64e-macho",
            "arm64e-apple-darwin",
            vec!["-march=armv8.3-a", "-mbranch-protection=pac-ret+b-key", "-O1"],
        ),
        ("riscv64-elf", "riscv64-linux-gnu", vec!["-march=rv64gc", "-O1"]),
    ] {
        // 1. Floating-point lifting & decompilation
        let fp_obj = temp_path(&format!("v3_fp_{label}.o"));
        let mut args = vec![format!("--target={target}")];
        args.extend(extra_fp_flags.iter().map(|s| s.to_string()));
        args.extend(["-c".into(), fp_path.to_str().unwrap().into(), "-o".into(), fp_obj.to_str().unwrap().into()]);
        assert!(Command::new("clang").args(&args).status().unwrap().success(), "clang fp failed for {label}");

        let eng_fp = Engine::from_file(&fp_obj).unwrap();
        let dec_fp = eng_fp.decompile_all(false, &EmitOptions::default()).unwrap();
        assert!(
            dec_fp.contains("double dot_product(const double *a, const double *b")
                && dec_fp.contains("double sum = 0.0;")
                && dec_fp.contains("return sum;"),
            "{label}: expected clean dot_product:\n{dec_fp}"
        );
        assert!(
            dec_fp.contains("double circle_area(double x)") && dec_fp.contains("3.14159"),
            "{label}: expected clean circle_area:\n{dec_fp}"
        );
        assert!(
            dec_fp.contains("int f_to_i(double x)") && dec_fp.contains("1.5"),
            "{label}: expected clean f_to_i:\n{dec_fp}"
        );
        assert!(
            dec_fp.contains("double clamp_pos(double x)"),
            "{label}: expected clean clamp_pos:\n{dec_fp}"
        );

        // 2. Jump-table switch recovery (13 cases)
        let jt_obj = temp_path(&format!("v3_jt_{label}.o"));
        assert!(
            Command::new("clang")
                .args([
                    &format!("--target={target}"),
                    "-O2",
                    "-c",
                    jt_path.to_str().unwrap(),
                    "-o",
                    jt_obj.to_str().unwrap(),
                ])
                .status()
                .unwrap()
                .success(),
            "clang jt failed for {label}"
        );
        let eng_jt = Engine::from_file(&jt_obj).unwrap();
        let dec_jt = eng_jt.decompile_all(false, &EmitOptions::default()).unwrap();
        assert!(dec_jt.contains("switch (a)"), "{label}: expected switch (a):\n{dec_jt}");
        for k in 1..=13 {
            assert!(
                dec_jt.contains(&format!("case {k}:")) && dec_jt.contains(&format!("f{k}(")),
                "{label}: expected case {k} calling f{k}:\n{dec_jt}"
            );
        }
        assert!(dec_jt.contains("default:\n        return -1;"), "{label}: expected default:\n{dec_jt}");
    }
}

#[test]
fn globals_and_rodata_lookup_tables_roundtrip_v3() {
    let g_src = r#"
int g_counter = 10;
int g_bss_sum;
static const int g_lut[4] = {10, 25, 40, 55};
static const double g_weights[3] = {1.5, 2.5, 4.0};

void add_from_lut(int idx) {
    g_counter += g_lut[idx];
    g_bss_sum += g_counter;
}

int get_counter(void) {
    return g_counter + g_bss_sum;
}

double weighted(int idx, double x) {
    return g_weights[idx] * x;
}

int day_points(int d) {
    switch (d) {
    case 1: return 10;
    case 2: return 25;
    case 3: return 40;
    case 4: return 55;
    case 5: return 70;
    case 6:
    case 7: return 100;
    default: return -1;
    }
}
"#;
    let src_path = temp_path("v3_globals.c");
    std::fs::write(&src_path, g_src).unwrap();

    // 1. x86-64 GCC -O2 executable (with CSWTCH lookup table!) + full round-trip compile & run!
    let x64_exe = temp_path("v3_globals_x64");
    let x64_driver_src = format!(
        "#include <stdio.h>\n{g_src}\nint main(void) {{ add_from_lut(1); add_from_lut(3); printf(\"cnt=%d w=%.2f sw=%d,%d,%d\\n\", get_counter(), weighted(2, 3.0), day_points(3), day_points(7), day_points(99)); return 0; }}\n"
    );
    let x64_full_c = temp_path("v3_globals_x64_full.c");
    std::fs::write(&x64_full_c, &x64_driver_src).unwrap();
    assert!(Command::new("gcc")
        .args(["-O2", x64_full_c.to_str().unwrap(), "-o", x64_exe.to_str().unwrap()])
        .status()
        .unwrap()
        .success());

    let eng_x64 = Engine::from_file(&x64_exe).unwrap();
    let dec_x64 = eng_x64.decompile_all(false, &EmitOptions::default()).unwrap();
    assert!(dec_x64.contains("static int g_counter = 10;"), "expected g_counter:\n{dec_x64}");
    assert!(dec_x64.contains("static int g_bss_sum = 0;"), "expected g_bss_sum:\n{dec_x64}");
    assert!(dec_x64.contains("static const int g_lut[4] = {10, 25, 40, 55};"), "expected g_lut:\n{dec_x64}");
    assert!(dec_x64.contains("static const double g_weights[3] = {1.5, 2.5, 4.0};"), "expected g_weights:\n{dec_x64}");
    assert!(dec_x64.contains("{10, 25, 40, 55, 70, 100, 100};"), "expected recovered CSWTCH rodata table:\n{dec_x64}");
    assert!(!dec_x64.contains("CSWTCH."), "symbol dots must be sanitized to valid C identifiers:\n{dec_x64}");

    // Round-trip compile the recovered globals + functions with -Wall -Wextra -Werror!
    // Note: GCC -O2 places `main` first in `.text.startup`, so strip only `main`'s body and keep all other functions!
    let main_pos = dec_x64.find("int main(void)").expect("main must exist");
    let after_main = dec_x64[main_pos..]
        .find("\n}\n")
        .map(|off| main_pos + off + 3)
        .unwrap_or(dec_x64.len());
    let without_main = format!("{}{}", &dec_x64[..main_pos], &dec_x64[after_main..]);
    let rt_src = format!(
        "#include <stdio.h>\n{without_main}\nint main(void) {{ add_from_lut(1); add_from_lut(3); printf(\"cnt=%d w=%.2f sw=%d,%d,%d\\n\", get_counter(), weighted(2, 3.0), day_points(3), day_points(7), day_points(99)); return 0; }}\n"
    );
    let rt_c = temp_path("v3_globals_rt.c");
    let rt_bin = temp_path("v3_globals_rt_bin");
    std::fs::write(&rt_c, &rt_src).unwrap();
    let cc = Command::new("gcc")
        .args(["-Wall", "-Wextra", "-Werror", rt_c.to_str().unwrap(), "-o", rt_bin.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        cc.status.success(),
        "v0.3 globals decompiled C failed -Wall -Wextra -Werror:\n{}\n--- CODE ---\n{}",
        String::from_utf8_lossy(&cc.stderr),
        rt_src
    );
    let orig_out = Command::new(&x64_exe).output().unwrap();
    let rt_out = Command::new(&rt_bin).output().unwrap();
    assert_eq!(
        String::from_utf8_lossy(&orig_out.stdout),
        String::from_utf8_lossy(&rt_out.stdout),
        "v0.3 globals round-trip output must match original binary!"
    );

    // 2. Verify ARM64e Mach-O, AArch64 ELF, and RV64 ELF global & table recovery!
    for (label, flags) in [
        ("aarch64", vec!["--target=aarch64-linux-gnu", "-O1"]),
        ("arm64e", vec!["--target=arm64e-apple-darwin", "-march=armv8.3-a", "-mbranch-protection=pac-ret+b-key", "-O1"]),
        ("riscv64", vec!["--target=riscv64-linux-gnu", "-march=rv64gc", "-O1"]),
    ] {
        let obj = temp_path(&format!("v3_globals_{label}.o"));
        let mut cmd = Command::new("clang");
        cmd.args(&flags).args(["-c", src_path.to_str().unwrap(), "-o", obj.to_str().unwrap()]);
        assert!(cmd.status().unwrap().success(), "clang failed for {label}");
        let e = Engine::from_file(&obj).unwrap();
        let dec = e.decompile_all(false, &EmitOptions::default()).unwrap();
        assert!(dec.contains("static int g_counter = 10;"), "{label}: expected g_counter:\n{dec}");
        assert!(dec.contains("static const int g_lut[4] = {10, 25, 40, 55};"), "{label}: expected g_lut:\n{dec}");
        assert!(dec.contains("static int g_bss_sum = 0;"), "{label}: expected g_bss_sum:\n{dec}");
        assert!(dec.contains("static const double g_weights[3] = {1.5, 2.5, 4.0};"), "{label}: expected g_weights:\n{dec}");
        assert!(dec.contains("g_weights[a]"), "{label}: expected g_weights[a]:\n{dec}");
    }
}

#[test]
fn auto_includes_prototypes_fortify_and_sse2_math() {
    let src = r#"
#include <math.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct Node {
    int val;
    struct Node *next;
} Node;

int is_odd(int n);

int is_even(int n) {
    if (n == 0) return 1;
    return is_odd(n - 1);
}

int is_odd(int n) {
    if (n == 0) return 0;
    return is_even(n - 1);
}

int list_sum(const Node *head) {
    int sum = 0;
    while (head != NULL) {
        sum += head->val;
        head = head->next;
    }
    return sum;
}

double hyp(double a, double b) {
    return sqrt(a * a + b * b);
}

double abs_val(double x) {
    return fabs(x);
}

double neg_val(double x) {
    return -x;
}

char *dup_str(const char *s) {
    size_t n = strlen(s) + 1;
    char *p = (char *)malloc(n);
    memcpy(p, s, n);
    return p;
}

int main(int argc, char **argv) {
    (void)argv;
    char *d = dup_str("ReOxide");
    printf("argc=%d len=%zu ev=%d hyp=%.2f ab=%.2f ng=%.2f\n",
           argc, strlen(d), is_even(6), hyp(3.0, 4.0), abs_val(-7.5), neg_val(2.25));
    free(d);
    puts("done");
    return 0;
}
"#;
    let src_path = temp_path("auto_inc.c");
    let bin_o0 = temp_path("auto_inc_o0");
    let bin_o2 = temp_path("auto_inc_o2");
    std::fs::write(&src_path, src).unwrap();

    for (flag, out) in [("-O0", &bin_o0), ("-O2", &bin_o2)] {
        let st = Command::new("gcc")
            .args([flag, src_path.to_str().unwrap(), "-lm", "-o", out.to_str().unwrap()])
            .status()
            .expect("gcc must be available");
        assert!(st.success(), "gcc {flag} failed");
    }

    // 1. -O0 full decompilation: verify automatic #includes, mutual-recursion forward prototype,
    //    SSE2 fabs/neg/sqrt lifting, and direct compilation with -std=c11 -Wall -Wextra -Werror!
    let eng0 = Engine::from_file(&bin_o0).unwrap();
    let dec0 = eng0.decompile_all(false, &EmitOptions::default()).unwrap();
    assert!(dec0.contains("#include <math.h>\n"), "expected <math.h>:\n{dec0}");
    assert!(dec0.contains("#include <stdio.h>\n"), "expected <stdio.h>:\n{dec0}");
    assert!(dec0.contains("#include <stdlib.h>\n"), "expected <stdlib.h>:\n{dec0}");
    assert!(dec0.contains("#include <string.h>\n"), "expected <string.h>:\n{dec0}");
    // <stddef.h> is redundant when <stdio.h>/<stdlib.h>/<string.h> are already included.
    assert!(!dec0.contains("#include <stddef.h>\n"), "redundant <stddef.h> should be elided:\n{dec0}");
    // Forward prototype for mutual recursion (`is_even` calls `is_odd` defined later).
    assert!(dec0.contains("int is_odd(int n);\n"), "expected forward prototype for is_odd:\n{dec0}");
    assert!(dec0.contains("fabs("), "expected -O0 SSE2 fabs lifting:\n{dec0}");
    assert!(dec0.contains("return -"), "expected -O0 SSE2 unary neg lifting:\n{dec0}");
    // Single-function decompile of `list_sum` alone must include <stddef.h> for `NULL`.
    let sigs0 = eng0.compute_internal_signatures();
    let list_only = eng0
        .decompile_function(&eng0.find_function("list_sum").unwrap(), &sigs0, &EmitOptions::default())
        .unwrap();
    assert!(list_only.starts_with("#include <stddef.h>\n\n"), "expected standalone <stddef.h>:\n{list_only}");
    // Disabling includes via EmitOptions must omit all `#include` lines.
    let no_inc = eng0
        .decompile_all(false, &EmitOptions { emit_includes: false, ..EmitOptions::default() })
        .unwrap();
    assert!(!no_inc.contains("#include"), "expected no #include when emit_includes=false:\n{no_inc}");

    let dec0_c = temp_path("auto_inc_dec0.c");
    let dec0_bin = temp_path("auto_inc_dec0_bin");
    std::fs::write(&dec0_c, &dec0).unwrap();
    let cc0 = Command::new("gcc")
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            dec0_c.to_str().unwrap(),
            "-lm",
            "-o",
            dec0_bin.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        cc0.status.success(),
        "auto-included -O0 C failed direct -Wall -Wextra -Werror compile:\n{}\n--- CODE ---\n{}",
        String::from_utf8_lossy(&cc0.stderr),
        dec0
    );
    let orig_out = Command::new(&bin_o0).output().unwrap();
    let dec0_out = Command::new(&dec0_bin).output().unwrap();
    assert_eq!(
        String::from_utf8_lossy(&orig_out.stdout),
        String::from_utf8_lossy(&dec0_out.stdout),
        "auto-included -O0 decompiled output must match original binary!"
    );

    // 2. -O2 decompilation: verify SSE2 sqrtsd/andpd/xorpd lifting, de-fortification of
    //    `__printf_chk` / `__memcpy_chk`, canonical `main(int argc, char **argv)`, and prototypes.
    let eng2 = Engine::from_file(&bin_o2).unwrap();
    let dec2 = eng2.decompile_all(false, &EmitOptions::default()).unwrap();
    assert!(dec2.contains("#include <math.h>\n"), "expected <math.h> at -O2:\n{dec2}");
    assert!(dec2.contains("#include <stdio.h>\n"), "expected <stdio.h> at -O2:\n{dec2}");
    assert!(dec2.contains("#include <stdlib.h>\n"), "expected <stdlib.h> at -O2:\n{dec2}");
    assert!(dec2.contains("#include <string.h>\n"), "expected <string.h> at -O2:\n{dec2}");
    assert!(!dec2.contains("__printf_chk"), "expected de-fortified printf at -O2:\n{dec2}");
    assert!(!dec2.contains("__memcpy_chk"), "expected de-fortified memcpy at -O2:\n{dec2}");
    assert!(
        dec2.contains("double hyp(double a, double b)") && dec2.contains("sqrt(a * a + b * b)"),
        "expected clean SSE2 sqrtsd lifting for hyp at -O2:\n{dec2}"
    );
    assert!(
        dec2.contains("double abs_val(double") && dec2.contains("fabs("),
        "expected clean SSE2 andpd->fabs lifting for abs_val at -O2:\n{dec2}"
    );
    assert!(
        dec2.contains("double neg_val(double") && dec2.contains("return -"),
        "expected clean SSE2 xorpd->neg lifting for neg_val at -O2:\n{dec2}"
    );
    assert!(
        dec2.contains("int main(int argc, char **argv)"),
        "expected canonical 2-arg main signature at -O2:\n{dec2}"
    );
}

#[test]
fn decompile_split_multi_file_roundtrip() {
    let src = r#"
#include <math.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct Node {
    int val;
    struct Node *next;
} Node;

static int g_counter = 10;
static const int g_lut[4] = {10, 25, 40, 55};

int is_odd(int n);

int is_even(int n) {
    if (n == 0) return 1;
    return is_odd(n - 1);
}

int is_odd(int n) {
    if (n == 0) return 0;
    return is_even(n - 1);
}

void add_from_lut(int idx) {
    g_counter += g_lut[idx];
}

int get_counter(void) {
    return g_counter;
}

int list_sum(const Node *head) {
    int sum = 0;
    while (head != NULL) {
        sum += head->val;
        head = head->next;
    }
    return sum;
}

double hyp(double a, double b) {
    return sqrt(a * a + b * b);
}

// Intentionally shadows POSIX <unistd.h> `dup` to verify split files don't pull in <unistd.h>.
char *dup(const char *s) {
    size_t n = strlen(s) + 1;
    char *p = (char *)malloc(n);
    memcpy(p, s, n);
    return p;
}

int main(void) {
    add_from_lut(1);
    add_from_lut(3);
    char *copy = dup("SplitOK");
    printf("cnt=%d ev=%d hyp=%.2f s=%s len=%zu\n",
           get_counter(), is_even(6), hyp(3.0, 4.0), copy, strlen(copy));
    free(copy);
    return 0;
}
"#;
    let src_path = temp_path("split_demo.c");
    let bin_path = temp_path("split_demo_bin");
    let out_dir = temp_path("split_demo_out");
    let _ = std::fs::remove_dir_all(&out_dir);
    std::fs::write(&src_path, src).unwrap();

    let cc = Command::new("gcc")
        .args(["-O0", src_path.to_str().unwrap(), "-lm", "-o", bin_path.to_str().unwrap()])
        .status()
        .expect("gcc must be available");
    assert!(cc.success(), "gcc failed compiling split_demo");

    let engine = Engine::from_file(&bin_path).unwrap();
    let split = engine
        .decompile_split("split_demo", false, &EmitOptions::default())
        .unwrap();
    assert_eq!(split.header_name.as_deref(), Some("split_demo.h"));
    assert!(split.warnings.is_empty(), "unexpected warnings: {:?}", split.warnings);

    let written = split.write_to_dir(&out_dir).unwrap();
    let filenames: Vec<&str> = split.files.iter().map(|f| f.filename.as_str()).collect();
    for expected in [
        "split_demo.h",
        "globals.c",
        "main.c",
        "add_from_lut.c",
        "get_counter.c",
        "list_sum.c",
        "hyp.c",
        "dup.c",
        "is_even.c",
        "is_odd.c",
    ] {
        assert!(
            filenames.contains(&expected),
            "missing `{expected}` in generated files: {filenames:?}"
        );
    }

    let header = std::fs::read_to_string(out_dir.join("split_demo.h")).unwrap();
    assert!(header.contains("#ifndef REOXIDE_SPLIT_DEMO_H\n"), "{header}");
    assert!(header.contains("typedef struct Node"), "{header}");
    assert!(header.contains("extern int g_counter;"), "{header}");
    assert!(header.contains("extern const int g_lut[4];"), "{header}");
    assert!(header.contains("void add_from_lut(int"), "{header}");
    assert!(header.contains("int is_odd(int n);"), "{header}");

    let globals_c = std::fs::read_to_string(out_dir.join("globals.c")).unwrap();
    assert!(globals_c.contains("#include \"split_demo.h\""), "{globals_c}");
    assert!(globals_c.contains("int g_counter = 10;"), "{globals_c}");
    assert!(!globals_c.contains("static int g_counter"), "globals.c must use external linkage:\n{globals_c}");

    let main_c = std::fs::read_to_string(out_dir.join("main.c")).unwrap();
    assert!(main_c.contains("#include \"split_demo.h\""), "{main_c}");
    assert!(main_c.contains("#include <stdio.h>"), "{main_c}");
    assert!(!main_c.contains("<unistd.h>"), "user `dup()` must not trigger <unistd.h>:\n{main_c}");

    let hyp_c = std::fs::read_to_string(out_dir.join("hyp.c")).unwrap();
    assert!(hyp_c.contains("#include \"split_demo.h\""), "{hyp_c}");
    assert!(hyp_c.contains("#include <math.h>"), "{hyp_c}");
    assert!(!hyp_c.contains("<stdio.h>"), "{hyp_c}");

    // Compile and link ALL generated `.c` files directly with -std=c11 -Wall -Wextra -Werror!
    let c_files: Vec<String> = written
        .iter()
        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("c"))
        .map(|p| p.to_string_lossy().into_owned())
        .collect();
    let rebuilt_bin = temp_path("split_demo_rebuilt");
    let link = Command::new("gcc")
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror"])
        .args(&c_files)
        .args(["-lm", "-o", rebuilt_bin.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        link.status.success(),
        "split multi-file C failed compile/link:\n{}\nfiles={:?}",
        String::from_utf8_lossy(&link.stderr),
        c_files
    );

    let orig_out = Command::new(&bin_path).output().unwrap();
    let rebuilt_out = Command::new(&rebuilt_bin).output().unwrap();
    assert_eq!(
        String::from_utf8_lossy(&orig_out.stdout),
        String::from_utf8_lossy(&rebuilt_out.stdout),
        "multi-file split binary output must match original binary!"
    );
}

#[test]
fn multi_language_cpp_rust_go_detection_demangling_and_roundtrip() {
    use reoxide_core::{SourceLanguage, TargetLanguage};

    // --- 1. C++ binary: namespaces, overloads, const/non-const class methods, single-file & --split round-trip ---
    let cpp_src = r#"
#include <cstdio>
#include <cmath>

namespace math {
struct Vec2 {
    double x;
    double y;
    double length() const {
        return std::sqrt(x * x + y * y);
    }
    void scale(double factor) {
        x *= factor;
        y *= factor;
    }
};

int clamp_val(int v, int lo, int hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}
} // namespace math

int add_overloaded(int a, int b) { return a + b; }
double add_overloaded(double a, double b) { return a + b; }

int main() {
    math::Vec2 v{3.0, 4.0};
    v.scale(2.0);
    std::printf("len=%.2f c=%d i=%d d=%.1f\n",
        v.length(), math::clamp_val(15, 0, 10),
        add_overloaded(3, 4), add_overloaded(1.5, 2.5));
    return 0;
}
"#;
    let cpp_path = temp_path("ml_demo.cpp");
    let cpp_bin = temp_path("ml_demo_bin");
    std::fs::write(&cpp_path, cpp_src).unwrap();
    let gxx = Command::new("g++")
        .args([
            "-O0",
            "-fno-exceptions",
            cpp_path.to_str().unwrap(),
            "-o",
            cpp_bin.to_str().unwrap(),
        ])
        .status()
        .expect("g++ must be available");
    assert!(gxx.success(), "g++ failed compiling ml_demo.cpp");

    let eng = Engine::from_file(&cpp_bin).unwrap();
    assert_eq!(eng.image.source_language, SourceLanguage::Cpp);

    // Demangled function lookup by qualified name.
    assert!(eng.find_function("math::clamp_val").is_ok());
    assert!(eng.find_function("math::Vec2::length").is_ok());

    let cpp_opts = EmitOptions {
        lang: TargetLanguage::Cpp,
        ..EmitOptions::default()
    };

    // Single-file C++ output & g++ -std=c++17 -Wall -Wextra -Werror round-trip.
    let dec_cpp = eng.decompile_all(false, &cpp_opts).unwrap();
    assert!(dec_cpp.contains("#include <cmath>\n"), "{dec_cpp}");
    assert!(dec_cpp.contains("#include <cstdio>\n"), "{dec_cpp}");
    assert!(dec_cpp.contains("namespace math"), "{dec_cpp}");
    assert!(dec_cpp.contains("struct Vec2"), "{dec_cpp}");
    assert!(dec_cpp.contains("double math::Vec2::length() const"), "{dec_cpp}");
    assert!(dec_cpp.contains("void math::Vec2::scale(double"), "{dec_cpp}");
    assert!(dec_cpp.contains("int add_overloaded(int"), "{dec_cpp}");
    assert!(dec_cpp.contains("double add_overloaded(double"), "{dec_cpp}");

    let dec_cpp_path = temp_path("ml_demo_dec.cpp");
    let dec_cpp_bin = temp_path("ml_demo_dec_bin");
    std::fs::write(&dec_cpp_path, &dec_cpp).unwrap();
    let cc_single = Command::new("g++")
        .args([
            "-std=c++17",
            "-Wall",
            "-Wextra",
            "-Werror",
            dec_cpp_path.to_str().unwrap(),
            "-o",
            dec_cpp_bin.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        cc_single.status.success(),
        "C++ single-file output failed g++ -Wall -Wextra -Werror:\n{}\n--- CODE ---\n{}",
        String::from_utf8_lossy(&cc_single.stderr),
        dec_cpp
    );
    let orig_out = Command::new(&cpp_bin).output().unwrap();
    let single_out = Command::new(&dec_cpp_bin).output().unwrap();
    assert_eq!(orig_out.stdout, single_out.stdout);

    // Multi-file `--split` C++ output (.hpp + .cpp) & g++ compile/link round-trip.
    let split_dir = temp_path("ml_demo_split_cpp");
    let _ = std::fs::remove_dir_all(&split_dir);
    let split = eng.decompile_split("ml_demo", false, &cpp_opts).unwrap();
    assert_eq!(split.header_name.as_deref(), Some("ml_demo.hpp"));
    let written = split.write_to_dir(&split_dir).unwrap();
    let fnames: Vec<&str> = split.files.iter().map(|f| f.filename.as_str()).collect();
    for expected in [
        "ml_demo.hpp",
        "math_clamp_val.cpp",
        "add_overloaded.cpp",
        "add_overloaded_2.cpp",
        "math_Vec2_length.cpp",
        "math_Vec2_scale.cpp",
        "main.cpp",
    ] {
        assert!(fnames.contains(&expected), "missing {expected} in {fnames:?}");
    }
    let cpp_files: Vec<String> = written
        .iter()
        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("cpp"))
        .map(|p| p.to_string_lossy().into_owned())
        .collect();
    let split_cpp_bin = temp_path("ml_demo_split_bin");
    let cc_split = Command::new("g++")
        .args(["-std=c++17", "-Wall", "-Wextra", "-Werror"])
        .args(&cpp_files)
        .args(["-o", split_cpp_bin.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        cc_split.status.success(),
        "C++ --split output failed g++ compile/link:\n{}",
        String::from_utf8_lossy(&cc_split.stderr)
    );
    let split_out = Command::new(&split_cpp_bin).output().unwrap();
    assert_eq!(orig_out.stdout, split_out.stdout);

    // --- 2. C binary decompiled to C++ (`static_cast`, `nullptr`, `<cstdio>`/`<cstdlib>`/`<cstring>`) ---
    let c_to_cpp_src = r#"
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct Node { int val; struct Node *next; } Node;
int list_sum(const Node *h) { int s = 0; while (h != NULL) { s += h->val; h = h->next; } return s; }
char *dup_s(const char *s) { size_t n = strlen(s) + 1; char *p = (char *)malloc(n); memcpy(p, s, n); return p; }
int main(void) { char *d = dup_s("C2CPP"); printf("%s %zu\n", d, strlen(d)); free(d); return 0; }
"#;
    let c2cpp_c = temp_path("c2cpp.c");
    let c2cpp_bin = temp_path("c2cpp_bin");
    let c2cpp_out = temp_path("c2cpp_dec.cpp");
    let c2cpp_rebuilt = temp_path("c2cpp_rebuilt");
    std::fs::write(&c2cpp_c, c_to_cpp_src).unwrap();
    assert!(Command::new("gcc")
        .args(["-O0", c2cpp_c.to_str().unwrap(), "-o", c2cpp_bin.to_str().unwrap()])
        .status()
        .unwrap()
        .success());
    let c_eng = Engine::from_file(&c2cpp_bin).unwrap();
    assert_eq!(c_eng.image.source_language, SourceLanguage::C);
    let dec_c2cpp = c_eng.decompile_all(false, &cpp_opts).unwrap();
    assert!(dec_c2cpp.contains("nullptr"), "expected nullptr in C++ mode:\n{dec_c2cpp}");
    assert!(dec_c2cpp.contains("static_cast<char *>"), "expected static_cast<char *> in C++ mode:\n{dec_c2cpp}");
    assert!(dec_c2cpp.contains("#include <cstdio>\n"), "{dec_c2cpp}");
    assert!(dec_c2cpp.contains("#include <cstdlib>\n"), "{dec_c2cpp}");
    assert!(dec_c2cpp.contains("#include <cstring>\n"), "{dec_c2cpp}");
    std::fs::write(&c2cpp_out, &dec_c2cpp).unwrap();
    let cc_c2cpp = Command::new("g++")
        .args([
            "-std=c++17",
            "-Wall",
            "-Wextra",
            "-Werror",
            c2cpp_out.to_str().unwrap(),
            "-o",
            c2cpp_rebuilt.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        cc_c2cpp.status.success(),
        "C-to-C++ decompiled output failed g++:\n{}\n--- CODE ---\n{}",
        String::from_utf8_lossy(&cc_c2cpp.stderr),
        dec_c2cpp
    );
    assert_eq!(
        Command::new(&c2cpp_bin).output().unwrap().stdout,
        Command::new(&c2cpp_rebuilt).output().unwrap().stdout
    );

    // --- 3. Rust binary detection & v0 symbol demangling (when rustc is installed) ---
    if Command::new("rustc").arg("--version").output().is_ok() {
        let rs_src = temp_path("ml_rust.rs");
        let rs_bin = temp_path("ml_rust_bin");
        std::fs::write(
            &rs_src,
            "mod calc { pub fn triple(x: i32) -> i32 { x * 3 } }\nfn main() { println!(\"{}\", calc::triple(7)); }\n",
        )
        .unwrap();
        if Command::new("rustc")
            .args(["-C", "opt-level=0", rs_src.to_str().unwrap(), "-o", rs_bin.to_str().unwrap()])
            .status()
            .is_ok_and(|s| s.success())
        {
            let r_eng = Engine::from_file(&rs_bin).unwrap();
            assert_eq!(r_eng.image.source_language, SourceLanguage::Rust);
            assert!(r_eng.find_function("ml_rust::calc::triple").is_ok());
        }
    }

    // --- 4. Go binary detection (when go is installed) ---
    if Command::new("go").arg("version").output().is_ok() {
        let go_src = temp_path("ml_go.go");
        let go_bin = temp_path("ml_go_bin");
        std::fs::write(
            &go_src,
            "package main\nimport \"fmt\"\nfunc main() { fmt.Println(42) }\n",
        )
        .unwrap();
        if Command::new("go")
            .args(["build", "-o", go_bin.to_str().unwrap(), go_src.to_str().unwrap()])
            .status()
            .is_ok_and(|s| s.success())
        {
            let g_eng = Engine::from_file(&go_bin).unwrap();
            assert_eq!(g_eng.image.source_language, SourceLanguage::Go);
        }
    }
}

#[test]
fn malformed_binaries_fail_gracefully_without_panics() {
    use reoxide_core::loader::BinaryImage;

    // 1. Empty / tiny / unrecognized inputs.
    assert!(BinaryImage::parse(&[]).is_err());
    assert!(BinaryImage::parse(&[0x7f, b'E']).is_err());
    assert!(BinaryImage::parse(&[0, 1, 2, 3, 4, 5]).is_err());

    // 2. Crafted ELF64 with huge shnum / overflow shoff / bogus shentsize.
    let mut bad_elf = vec![0u8; 64];
    bad_elf[0..4].copy_from_slice(b"\x7fELF");
    bad_elf[4] = 2; // ELF64
    bad_elf[5] = 1; // LE
    bad_elf[18..20].copy_from_slice(&62u16.to_le_bytes()); // x86-64
    bad_elf[40..48].copy_from_slice(&u64::MAX.to_le_bytes()); // e_shoff overflow
    bad_elf[58..60].copy_from_slice(&8u16.to_le_bytes()); // undersized e_shentsize
    bad_elf[60..62].copy_from_slice(&0xFFFFu16.to_le_bytes()); // huge e_shnum
    let img =
        BinaryImage::parse(&bad_elf).expect("malformed section table should safely ignore bogus shdrs");
    assert!(img.sections.is_empty());

    // 3. PE with overflowing e_lfanew.
    let mut bad_pe = vec![0u8; 0x40];
    bad_pe[0..2].copy_from_slice(b"MZ");
    bad_pe[0x3C..0x40].copy_from_slice(&u32::MAX.to_le_bytes());
    assert!(BinaryImage::parse(&bad_pe).is_err());

    // 4. Mach-O 64 with cmdsize == 0 (must not infinite-loop).
    let mut bad_macho = vec![0u8; 48];
    bad_macho[0..4].copy_from_slice(&0xFEED_FACFu32.to_le_bytes());
    bad_macho[4..8].copy_from_slice(&0x0100_0007u32.to_le_bytes()); // x86-64
    bad_macho[16..20].copy_from_slice(&5u32.to_le_bytes()); // ncmds = 5, cmdsize = 0
    let _ = BinaryImage::parse(&bad_macho);

    // 5. Self-recursive Fat Mach-O (slice offset == 0 pointing back to itself).
    let mut bad_fat = vec![0u8; 32];
    bad_fat[0..4].copy_from_slice(&0xCAFE_BABEu32.to_be_bytes());
    bad_fat[4..8].copy_from_slice(&1u32.to_be_bytes()); // nfat = 1
    bad_fat[8..12].copy_from_slice(&0x0100_000Cu32.to_be_bytes()); // ARM64
    bad_fat[16..20].copy_from_slice(&0u32.to_be_bytes()); // offset = 0 (self!)
    bad_fat[20..24].copy_from_slice(&32u32.to_be_bytes()); // size = 32
    assert!(BinaryImage::parse(&bad_fat).is_err());
}

#[test]
fn structuring_diamond_chain_with_panics_stays_linear() {
    use reoxide_core::codegen::{emit_c_function, EmitOptions};
    use reoxide_core::ir::{
        BinOp, CmpOp, CType, Expr, IrBlock, IrFunction, IrStmt, ParamInfo, Terminator, VarId,
    };
    use reoxide_core::loader::Arch;
    use reoxide_core::structuring::region::structure_function;
    use reoxide_core::structuring::CStmt;

    // Build a 30-stage chain of diamonds where every branch also has a panic/trap exit.
    // Previously, cloning `visited` across branches caused 2^30 exponential AST blowup.
    let n_stages = 30u64;
    let mut func = IrFunction::new(
        "panic_chain".into(),
        0x1000,
        0x2000,
        Arch::X86_64,
        false,
        0x1000,
    );
    func.params.push(ParamInfo {
        id: VarId::Param(0),
        ty: CType::i32(),
        name: Some("x".into()),
    });
    func.var_types.insert(VarId::Param(0), CType::i32());
    func.var_types.insert(VarId::Temp(0), CType::i32());
    func.ret_type = CType::i32();

    for i in 0..n_stages {
        let base = 0x1000 + i * 0x40;
        let next = 0x1000 + (i + 1) * 0x40;
        let left = base + 0x10;
        let right = base + 0x20;
        let panic_blk = base + 0x30;

        func.blocks.insert(
            base,
            IrBlock {
                addr: base,
                stmts: vec![],
                term: Terminator::Branch {
                    cond: Expr::Compare {
                        op: CmpOp::Eq,
                        lhs: Box::new(Expr::var(VarId::Param(0), 32)),
                        rhs: Box::new(Expr::int(i as i64, 32)),
                    },
                    true_target: left,
                    false_target: right,
                },
            },
        );
        func.blocks.insert(
            left,
            IrBlock {
                addr: left,
                stmts: vec![IrStmt::Assign {
                    dst: VarId::Temp(0),
                    bits: 32,
                    value: Expr::Binary {
                        op: BinOp::Add,
                        lhs: Box::new(Expr::var(VarId::Temp(0), 32)),
                        rhs: Box::new(Expr::int(1, 32)),
                        bits: 32,
                    },
                }],
                term: Terminator::Jump(next),
            },
        );
        func.blocks.insert(
            right,
            IrBlock {
                addr: right,
                stmts: vec![],
                term: Terminator::Branch {
                    cond: Expr::Compare {
                        op: CmpOp::SLt,
                        lhs: Box::new(Expr::var(VarId::Param(0), 32)),
                        rhs: Box::new(Expr::int(0, 32)),
                    },
                    true_target: panic_blk,
                    false_target: next,
                },
            },
        );
        func.blocks.insert(
            panic_blk,
            IrBlock {
                addr: panic_blk,
                stmts: vec![],
                term: Terminator::Unreachable,
            },
        );
    }
    let exit_addr = 0x1000 + n_stages * 0x40;
    func.blocks.insert(
        exit_addr,
        IrBlock {
            addr: exit_addr,
            stmts: vec![],
            term: Terminator::Return(Some(Expr::var(VarId::Temp(0), 32))),
        },
    );

    let t0 = std::time::Instant::now();
    let ast = structure_function(&func);
    let code = emit_c_function(&func, &ast, &EmitOptions::default());
    let elapsed = t0.elapsed();

    fn count_stmts(stmts: &[CStmt]) -> usize {
        let mut n = stmts.len();
        for s in stmts {
            match s {
                CStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    n += count_stmts(then_body) + count_stmts(else_body);
                }
                CStmt::While { body, .. }
                | CStmt::DoWhile { body, .. }
                | CStmt::For { body, .. } => {
                    n += count_stmts(body);
                }
                CStmt::Switch { cases, default, .. } => {
                    for (_, b) in cases {
                        n += count_stmts(b);
                    }
                    if let Some(d) = default {
                        n += count_stmts(d);
                    }
                }
                _ => {}
            }
        }
        n
    }

    let total_nodes = count_stmts(&ast);
    assert!(
        total_nodes < 200,
        "AST should remain O(V) linear (got {total_nodes} nodes)"
    );
    assert!(
        elapsed.as_millis() < 500,
        "structuring + codegen should finish well under 500ms (took {elapsed:?})"
    );
    assert!(code.contains("int panic_chain("), "{code}");
}





