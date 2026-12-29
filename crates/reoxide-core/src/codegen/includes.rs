//! Automatic `#include` directive inference for decompiled C output.
//!
//! The decompiler emits calls to C library functions (`printf`, `malloc`, `strlen`, ...) and uses
//! standard types/macros (`size_t`, `NULL`, `bool`, `uint8_t`, ...). For the output to be
//! recompilable without implicit-declaration errors, the matching standard headers must be
//! included. This module scans the final C text (skipping comments, string and char literals),
//! collects every referenced library symbol that is *not* defined by the decompiled code itself,
//! and produces a deterministic, de-duplicated `#include` block.

use std::collections::{BTreeSet, HashSet};

/// Canonical emission order of standard headers (keeps output stable and conventional).
const HEADER_ORDER: &[&str] = &[
    "assert.h",
    "ctype.h",
    "errno.h",
    "float.h",
    "inttypes.h",
    "limits.h",
    "math.h",
    "setjmp.h",
    "signal.h",
    "stdarg.h",
    "stdbool.h",
    "stddef.h",
    "stdint.h",
    "stdio.h",
    "stdlib.h",
    "string.h",
    "strings.h",
    "time.h",
    "unistd.h",
    "fcntl.h",
    "sys/types.h",
    "sys/stat.h",
    "sys/mman.h",
    "sys/socket.h",
    "arpa/inet.h",
    "pthread.h",
    "dlfcn.h",
];

/// Headers that already define `size_t` and `NULL`, making `<stddef.h>` redundant unless
/// `<stddef.h>`-only identifiers (`ptrdiff_t`, `offsetof`, `max_align_t`) are referenced.
const DEFINES_SIZE_T_AND_NULL: &[&str] = &["stdio.h", "stdlib.h", "string.h", "time.h", "unistd.h"];

/// Maps a C library *function* name (as called in the decompiled output) to its declaring header.
pub fn header_for_function(name: &str) -> Option<&'static str> {
    let h = match name {
        // <stdio.h>
        "printf" | "fprintf" | "sprintf" | "snprintf" | "vprintf" | "vfprintf" | "vsprintf"
        | "vsnprintf" | "dprintf" | "asprintf" | "vasprintf" | "scanf" | "fscanf" | "sscanf"
        | "vscanf" | "vfscanf" | "vsscanf" | "puts" | "fputs" | "putchar" | "putc" | "fputc"
        | "getchar" | "getc" | "fgetc" | "ungetc" | "gets" | "fgets" | "getline" | "getdelim"
        | "fopen" | "fdopen" | "freopen" | "fclose" | "fflush" | "fread" | "fwrite" | "fseek"
        | "fseeko" | "ftell" | "ftello" | "rewind" | "feof" | "ferror" | "clearerr" | "fileno"
        | "perror" | "remove" | "rename" | "tmpfile" | "tmpnam" | "setvbuf" | "setbuf"
        | "popen" | "pclose" | "putchar_unlocked" | "getchar_unlocked" | "fgetpos"
        | "fsetpos" | "flockfile" | "funlockfile" | "open_memstream" | "fmemopen" => "stdio.h",

        // <stdlib.h>
        "malloc" | "calloc" | "realloc" | "reallocarray" | "free" | "aligned_alloc"
        | "posix_memalign" | "exit" | "_Exit" | "abort" | "atexit" | "at_quick_exit"
        | "quick_exit" | "atoi" | "atol" | "atoll" | "atof" | "strtol" | "strtoul" | "strtoll"
        | "strtoull" | "strtod" | "strtof" | "strtold" | "qsort" | "bsearch" | "rand"
        | "srand" | "rand_r" | "random" | "srandom" | "drand48" | "srand48" | "lrand48"
        | "getenv" | "setenv" | "unsetenv" | "putenv" | "system" | "abs" | "labs" | "llabs"
        | "div" | "ldiv" | "lldiv" | "mkstemp" | "mkdtemp" | "realpath" | "arc4random"
        | "arc4random_uniform" => "stdlib.h",

        // <string.h>
        "memcpy" | "memmove" | "memset" | "memcmp" | "memchr" | "memrchr" | "memmem"
        | "mempcpy" | "strlen" | "strnlen" | "strcpy" | "strncpy" | "stpcpy" | "stpncpy"
        | "strcat" | "strncat" | "strcmp" | "strncmp" | "strcoll" | "strxfrm" | "strchr"
        | "strrchr" | "strchrnul" | "strstr" | "strcasestr" | "strpbrk" | "strspn"
        | "strcspn" | "strtok" | "strtok_r" | "strdup" | "strndup" | "strerror"
        | "strerror_r" | "strsignal" | "strsep" | "strlcpy" | "strlcat" | "explicit_bzero" => {
            "string.h"
        }

        // <strings.h>
        "strcasecmp" | "strncasecmp" | "bzero" | "bcopy" | "bcmp" | "ffs" | "index"
        | "rindex" => "strings.h",

        // <ctype.h> (incl. glibc table accessors used by inlined ctype macros)
        "isalnum" | "isalpha" | "isblank" | "iscntrl" | "isdigit" | "isgraph" | "islower"
        | "isprint" | "ispunct" | "isspace" | "isupper" | "isxdigit" | "isascii" | "tolower"
        | "toupper" | "__ctype_b_loc" | "__ctype_tolower_loc" | "__ctype_toupper_loc" => {
            "ctype.h"
        }

        // <math.h>
        "sqrt" | "sqrtf" | "sqrtl" | "cbrt" | "cbrtf" | "pow" | "powf" | "exp" | "expf"
        | "exp2" | "exp2f" | "expm1" | "log" | "logf" | "log2" | "log2f" | "log10" | "log10f"
        | "log1p" | "sin" | "sinf" | "cos" | "cosf" | "tan" | "tanf" | "asin" | "asinf"
        | "acos" | "acosf" | "atan" | "atanf" | "atan2" | "atan2f" | "sinh" | "cosh" | "tanh"
        | "asinh" | "acosh" | "atanh" | "fabs" | "fabsf" | "fabsl" | "floor" | "floorf"
        | "ceil" | "ceilf" | "round" | "roundf" | "lround" | "llround" | "trunc" | "truncf"
        | "rint" | "rintf" | "lrint" | "llrint" | "nearbyint" | "fmod" | "fmodf" | "remainder"
        | "hypot" | "hypotf" | "fmin" | "fminf" | "fmax" | "fmaxf" | "fma" | "fmaf" | "ldexp"
        | "frexp" | "modf" | "copysign" | "copysignf" | "nan" | "erf" | "erfc" | "tgamma"
        | "lgamma" => "math.h",

        // <inttypes.h>
        "strtoimax" | "strtoumax" | "imaxabs" | "imaxdiv" => "inttypes.h",

        // <time.h>
        "time" | "clock" | "difftime" | "mktime" | "localtime" | "localtime_r" | "gmtime"
        | "gmtime_r" | "strftime" | "asctime" | "ctime" | "nanosleep" | "clock_gettime"
        | "clock_settime" | "clock_getres" => "time.h",

        // <unistd.h>
        "read" | "write" | "close" | "lseek" | "pread" | "pwrite" | "dup" | "dup2" | "pipe"
        | "fork" | "vfork" | "execv" | "execve" | "execvp" | "execl" | "execlp" | "execle"
        | "_exit" | "getpid" | "getppid" | "getuid" | "geteuid" | "getgid" | "getegid"
        | "setuid" | "setgid" | "sleep" | "usleep" | "alarm" | "access" | "unlink" | "rmdir"
        | "chdir" | "getcwd" | "isatty" | "sysconf" | "sbrk" | "brk" | "getopt" | "link"
        | "symlink" | "readlink" | "ftruncate" | "truncate" | "fsync" | "gethostname"
        | "getpagesize" => "unistd.h",

        // <fcntl.h>
        "open" | "openat" | "creat" | "fcntl" => "fcntl.h",

        // <sys/stat.h>
        "stat" | "fstat" | "lstat" | "mkdir" | "chmod" | "fchmod" | "umask" => "sys/stat.h",

        // <sys/mman.h>
        "mmap" | "munmap" | "mprotect" | "msync" | "madvise" => "sys/mman.h",

        // <sys/socket.h>
        "socket" | "bind" | "listen" | "accept" | "connect" | "send" | "recv" | "sendto"
        | "recvfrom" | "setsockopt" | "getsockopt" | "shutdown" => "sys/socket.h",

        // <arpa/inet.h>
        "htons" | "htonl" | "ntohs" | "ntohl" | "inet_pton" | "inet_ntop" | "inet_addr" => {
            "arpa/inet.h"
        }

        // <signal.h>
        "signal" | "raise" | "kill" | "sigaction" | "sigemptyset" | "sigfillset"
        | "sigaddset" | "sigdelset" | "sigprocmask" => "signal.h",

        // <setjmp.h>
        "setjmp" | "longjmp" | "_setjmp" | "sigsetjmp" | "siglongjmp" => "setjmp.h",

        // <assert.h>
        "assert" | "__assert_fail" | "__assert_rtn" | "_assert" => "assert.h",

        // <errno.h>
        "__errno_location" | "__error" | "_errno" => "errno.h",

        // <pthread.h>
        "pthread_create" | "pthread_join" | "pthread_detach" | "pthread_exit"
        | "pthread_self" | "pthread_mutex_init" | "pthread_mutex_lock"
        | "pthread_mutex_unlock" | "pthread_mutex_destroy" | "pthread_cond_init"
        | "pthread_cond_wait" | "pthread_cond_signal" | "pthread_cond_broadcast"
        | "pthread_cond_destroy" | "pthread_once" => "pthread.h",

        // <dlfcn.h>
        "dlopen" | "dlsym" | "dlclose" | "dlerror" => "dlfcn.h",

        _ => return None,
    };
    Some(h)
}

/// Maps a standard *type, macro or global object* identifier to its declaring header.
pub fn header_for_identifier(name: &str) -> Option<&'static str> {
    let h = match name {
        "size_t" | "ptrdiff_t" | "NULL" | "offsetof" | "max_align_t" => "stddef.h",
        "bool" | "true" | "false" => "stdbool.h",
        "int8_t" | "int16_t" | "int32_t" | "int64_t" | "uint8_t" | "uint16_t" | "uint32_t"
        | "uint64_t" | "intptr_t" | "uintptr_t" | "intmax_t" | "uintmax_t" | "INT8_MIN"
        | "INT8_MAX" | "INT16_MIN" | "INT16_MAX" | "INT32_MIN" | "INT32_MAX" | "INT64_MIN"
        | "INT64_MAX" | "UINT8_MAX" | "UINT16_MAX" | "UINT32_MAX" | "UINT64_MAX"
        | "SIZE_MAX" => "stdint.h",
        "PRId64" | "PRIu64" | "PRIx64" | "PRIX64" | "SCNd64" | "SCNu64" => "inttypes.h",
        "INT_MAX" | "INT_MIN" | "UINT_MAX" | "LONG_MAX" | "LONG_MIN" | "ULONG_MAX"
        | "CHAR_BIT" => "limits.h",
        "FLT_MAX" | "DBL_MAX" | "FLT_MIN" | "DBL_MIN" | "FLT_EPSILON" | "DBL_EPSILON" => {
            "float.h"
        }
        "FILE" | "stdin" | "stdout" | "stderr" | "EOF" | "fpos_t" => "stdio.h",
        "EXIT_SUCCESS" | "EXIT_FAILURE" | "RAND_MAX" => "stdlib.h",
        "errno" => "errno.h",
        "va_list" | "va_start" | "va_end" | "va_arg" | "va_copy" => "stdarg.h",
        "ssize_t" | "pid_t" | "off_t" | "uid_t" | "gid_t" | "mode_t" => "sys/types.h",
        "time_t" | "clock_t" | "CLOCKS_PER_SEC" => "time.h",
        "jmp_buf" => "setjmp.h",
        "INFINITY" | "NAN" | "HUGE_VAL" | "M_PI" => "math.h",
        "pthread_t" | "pthread_mutex_t" | "pthread_cond_t" => "pthread.h",
        _ => return None,
    };
    Some(h)
}

#[derive(Debug)]
struct Token<'a> {
    ident: &'a str,
    depth: usize,
    paren_depth: usize,
    after_top_eq: bool,
    is_member_access: bool,
    next: Option<u8>,
}

/// Streams C/C++ identifier tokens from `code`, skipping comments, string literals and char literals,
/// invoking `on_token` for each identifier without allocating a token vector.
fn visit_identifiers<'a>(code: &'a str, mut on_token: impl FnMut(Token<'a>)) {
    let bytes = code.as_bytes();
    let mut depth = 0usize;
    let mut paren_depth = 0usize;
    let mut after_top_eq = false;
    let mut prev1: Option<u8> = None;
    let mut prev2: Option<u8> = None;
    let mut i = 0usize;
    let mut at_line_start = true;
    while i < bytes.len() {
        let c = bytes[i];
        match c {
            b'\n' => {
                at_line_start = true;
                i += 1;
                continue;
            }
            b' ' | b'\t' | b'\r' => {
                i += 1;
                continue;
            }
            // Preprocessor directives (e.g. pre-existing `#include` lines): skip to end of line.
            b'#' if at_line_start => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            _ => {}
        }
        at_line_start = false;
        match c {
            b'/' if bytes.get(i + 1) == Some(&b'/') => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'/' if bytes.get(i + 1) == Some(&b'*') => {
                i += 2;
                while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                    i += 1;
                }
                i = (i + 2).min(bytes.len());
            }
            b'"' | b'\'' => {
                let quote = c;
                i += 1;
                while i < bytes.len() && bytes[i] != quote {
                    if bytes[i] == b'\\' {
                        i += 1;
                    }
                    i += 1;
                }
                i += 1;
                prev2 = prev1;
                prev1 = Some(quote);
            }
            b'{' => {
                depth += 1;
                prev2 = prev1;
                prev1 = Some(c);
                i += 1;
            }
            b'}' => {
                depth = depth.saturating_sub(1);
                prev2 = prev1;
                prev1 = Some(c);
                i += 1;
            }
            b'(' => {
                paren_depth += 1;
                prev2 = prev1;
                prev1 = Some(c);
                i += 1;
            }
            b')' => {
                paren_depth = paren_depth.saturating_sub(1);
                prev2 = prev1;
                prev1 = Some(c);
                i += 1;
            }
            b'=' if depth == 0 && paren_depth == 0 => {
                after_top_eq = true;
                prev2 = prev1;
                prev1 = Some(c);
                i += 1;
            }
            b';' if depth == 0 && paren_depth == 0 => {
                after_top_eq = false;
                prev2 = prev1;
                prev1 = Some(c);
                i += 1;
            }
            b'0'..=b'9' => {
                // Numeric literal (incl. suffixes / hex digits) — never an identifier.
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'.') {
                    i += 1;
                }
                prev2 = prev1;
                prev1 = Some(b'0');
            }
            c if c.is_ascii_alphabetic() || c == b'_' => {
                let start = i;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                let mut j = i;
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                let is_member_access =
                    prev1 == Some(b'.') || (prev2 == Some(b'-') && prev1 == Some(b'>'));
                on_token(Token {
                    ident: &code[start..i],
                    depth,
                    paren_depth,
                    after_top_eq,
                    is_member_access,
                    next: bytes.get(j).copied(),
                });
                prev2 = prev1;
                prev1 = Some(b'a');
            }
            _ => {
                prev2 = prev1;
                prev1 = Some(c);
                i += 1;
            }
        }
    }
}

/// Infers the set of standard headers required by the given decompiled C source, in canonical order.
pub fn infer_includes(code: &str) -> Vec<&'static str> {
    infer_includes_for_lang(code, crate::demangle::TargetLanguage::C, &HashSet::new())
}

/// Like [`infer_includes`], plus an extra set of project-defined symbol names (e.g. functions,
/// structs, and globals declared in a shared header during multi-file `--split` export) so calls
/// to user functions with library-like names never pull in conflicting system headers.
pub fn infer_includes_with_defined(code: &str, extra_defined: &HashSet<&str>) -> Vec<&'static str> {
    infer_includes_for_lang(code, crate::demangle::TargetLanguage::C, extra_defined)
}

/// Maps a C standard header name to its C++ `<c*>` counterpart (or `None` to omit, e.g. `stdbool.h`).
fn map_c_header_to_cpp(c_header: &'static str) -> Option<&'static str> {
    let mapped = match c_header {
        "assert.h" => "cassert",
        "ctype.h" => "cctype",
        "errno.h" => "cerrno",
        "float.h" => "cfloat",
        "inttypes.h" => "cinttypes",
        "limits.h" => "climits",
        "math.h" => "cmath",
        "setjmp.h" => "csetjmp",
        "signal.h" => "csignal",
        "stdarg.h" => "cstdarg",
        "stdbool.h" => return None, // built-in in C++
        "stddef.h" => "cstddef",
        "stdint.h" => "cstdint",
        "stdio.h" => "cstdio",
        "stdlib.h" => "cstdlib",
        "string.h" => "cstring",
        "time.h" => "ctime",
        other => other, // POSIX headers stay as-is
    };
    Some(mapped)
}

/// Infers required standard headers for the specified target language (`C` or `C++`).
pub fn infer_includes_for_lang(
    code: &str,
    lang: crate::demangle::TargetLanguage,
    extra_defined: &HashSet<&str>,
) -> Vec<&'static str> {
    // Names declared/defined at file scope by the decompiled code itself (functions, globals,
    // typedefs). These shadow library names and must never pull in a conflicting header.
    let mut defined: HashSet<&str> = extra_defined.iter().copied().collect();
    // Only buffer tokens that actually match a known stdlib function or type/macro name.
    let mut candidates: Vec<(&str, &'static str)> = Vec::new();
    let mut seen_candidates: HashSet<(&str, &'static str)> = HashSet::new();

    visit_identifiers(code, |t| {
        if t.depth == 0
            && t.paren_depth == 0
            && !t.after_top_eq
            && matches!(t.next, Some(b'(' | b'=' | b';' | b'[' | b','))
        {
            defined.insert(t.ident);
        }
        if t.is_member_access {
            return;
        }
        if t.next == Some(b'(')
            && t.depth > 0
            && let Some(h) = header_for_function(t.ident)
        {
            if seen_candidates.insert((t.ident, h)) {
                candidates.push((t.ident, h));
            }
            return;
        }
        if let Some(h) = header_for_identifier(t.ident)
            && seen_candidates.insert((t.ident, h))
        {
            candidates.push((t.ident, h));
        }
    });

    let mut needed: BTreeSet<&'static str> = BTreeSet::new();
    let mut needs_strict_stddef = false;
    for (ident, h) in candidates {
        if defined.contains(ident) {
            continue;
        }
        if h == "stddef.h" && !matches!(ident, "size_t" | "NULL") {
            needs_strict_stddef = true;
        }
        needed.insert(h);
    }

    if !needs_strict_stddef && DEFINES_SIZE_T_AND_NULL.iter().any(|h| needed.contains(h)) {
        needed.remove("stddef.h");
    }

    let mut ordered_c: Vec<&'static str> = HEADER_ORDER
        .iter()
        .copied()
        .filter(|h| needed.contains(h))
        .collect();
    // Any header not listed in HEADER_ORDER (defensive) goes last, alphabetically.
    for h in &needed {
        if !ordered_c.contains(h) {
            ordered_c.push(h);
        }
    }

    match lang {
        crate::demangle::TargetLanguage::C => ordered_c,
        crate::demangle::TargetLanguage::Cpp => {
            let mut out: Vec<&'static str> = ordered_c
                .into_iter()
                .filter_map(map_c_header_to_cpp)
                .collect();
            if (code.contains("operator new(")
                || code.contains("operator new[](")
                || code.contains("operator delete(")
                || code.contains("operator delete[]("))
                && !out.contains(&"new")
            {
                out.push("new");
            }
            out
        }
    }
}

/// Formats the `#include` block for the given headers (empty string when none are needed).
pub fn format_include_block(headers: &[&str]) -> String {
    if headers.is_empty() {
        return String::new();
    }
    let mut s = String::new();
    for h in headers {
        s.push_str("#include <");
        s.push_str(h);
        s.push_str(">\n");
    }
    s.push('\n');
    s
}

/// Prepends the inferred `#include` block to decompiled C source.
pub fn prepend_includes(code: &str) -> String {
    prepend_includes_for_lang(code, crate::demangle::TargetLanguage::C)
}

/// Prepends the inferred `#include` block for the given target language (`C` or `C++`).
pub fn prepend_includes_for_lang(code: &str, lang: crate::demangle::TargetLanguage) -> String {
    let block = format_include_block(&infer_includes_for_lang(code, lang, &HashSet::new()));
    let mut out = String::with_capacity(block.len() + code.len());
    out.push_str(&block);
    out.push_str(code);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn infers_stdio_stdlib_string() {
        let code = "char *dup(const char *s) {\n    size_t n = strlen(s) + 1;\n    char *p = malloc(n);\n    memcpy(p, s, n);\n    printf(\"%s\\n\", p);\n    return p;\n}\n";
        assert_eq!(infer_includes(code), vec!["stdio.h", "stdlib.h", "string.h"]);
    }

    #[test]
    fn stddef_only_when_needed() {
        let code = "int list_sum(const Node *head) {\n    while (head != NULL) {\n        head = head->next;\n    }\n    return 0;\n}\n";
        assert_eq!(infer_includes(code), vec!["stddef.h"]);
        let code2 = "size_t f(const char *s) {\n    puts(s);\n    return 0;\n}\n";
        assert_eq!(infer_includes(code2), vec!["stdio.h"]);
    }

    #[test]
    fn ignores_strings_comments_and_user_definitions() {
        let code = "// calls printf(\nint abs(int x) {\n    return x < 0 ? -x : x;\n}\n\nint main(void) {\n    const char *s = \"malloc(1) sqrt(2)\";\n    return abs(-1) + (s != 0);\n}\n";
        assert!(infer_includes(code).is_empty());
    }

    #[test]
    fn types_and_math() {
        let code = "static uint8_t g_tbl[2] = {1, 2};\n\nbool f(double x) {\n    return sqrt(x) > 1.0;\n}\n";
        assert_eq!(infer_includes(code), vec!["math.h", "stdbool.h", "stdint.h"]);
    }

    #[test]
    fn global_initializers_and_member_accesses() {
        let code = "static void *g_ptr = NULL;\nstatic int g_err = EOF;\n\nint f(const Obj *s) {\n    return s->time + s->errno + (g_ptr == NULL) + g_err;\n}\n";
        assert_eq!(infer_includes(code), vec!["stdio.h"]);

        let null_only = "static void *g_ptr = NULL;\nint f(void) { return g_ptr == NULL; }\n";
        assert_eq!(infer_includes(null_only), vec!["stddef.h"]);
    }

    #[test]
    fn keeps_stddef_for_ptrdiff_t_and_respects_prototypes() {
        let code = "void *dup(const char *s);\n\nptrdiff_t f(const char *a, const char *b) {\n    puts(dup(a));\n    return a - b;\n}\n";
        assert_eq!(infer_includes(code), vec!["stddef.h", "stdio.h"]);
    }

    #[test]
    fn prepend_block_format() {
        let out = prepend_includes("int f(void) {\n    return puts(\"x\");\n}\n");
        assert!(out.starts_with("#include <stdio.h>\n\nint f(void)"));
        assert_eq!(
            prepend_includes("int f(void) {\n    return 0;\n}\n"),
            "int f(void) {\n    return 0;\n}\n"
        );
    }

    #[test]
    fn cpp_headers_map_to_c_wrappers_and_drop_stdbool() {
        let code = "bool f(double x) {\n    void *p = ::operator new(16);\n    ::operator delete(p);\n    printf(\"%.2f\\n\", sqrt(x));\n    return true;\n}\n";
        let hdrs = infer_includes_for_lang(
            code,
            crate::demangle::TargetLanguage::Cpp,
            &HashSet::new(),
        );
        assert_eq!(hdrs, vec!["cmath", "cstdio", "new"]);
    }
}
