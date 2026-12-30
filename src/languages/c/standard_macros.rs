//! Standard macros that Click's system headers leave out.
//!
//! Click's `<stdint.h>` and its other headers define only what the model
//! uses. A real header defines more, so a conditional that finds one of those
//! names undefined would select a branch no compiler selects. The names below
//! are the ones GCC's and Clang's headers define under the compiler options
//! of the hosted C profile. Compiler-specific names such as `__GNUC__` are not
//! listed.

/// Macros that C11 6.10.8 has the compiler itself define, with the
/// conditional ones GCC and Clang define for x86-64 Linux.
const PREDEFINED: &str = "\
    __DATE__ __FILE__ __LINE__ __STDC_HOSTED__ __STDC_IEC_559_COMPLEX__ __STDC_IEC_559__ \
    __STDC_IEC_60559_BFP__ __STDC_IEC_60559_COMPLEX__ __STDC_ISO_10646__ __STDC_UTF_16__ __STDC_UTF_32__ __STDC_VERSION__ __STDC__ __TIME__";

/// Each header's macros that Click's version does not define.
const HEADER_MACROS: &[(&str, &str)] = &[
    (
        "assert.h",
        "\
         static_assert",
    ),
    (
        "errno.h",
        "\
         E2BIG EACCES EADDRINUSE EADDRNOTAVAIL EADV EAFNOSUPPORT EALREADY EBADE EBADF EBADFD EBADMSG \
         EBADR EBADRQC EBADSLT EBFONT EBUSY ECANCELED ECHILD ECHRNG ECOMM ECONNABORTED ECONNREFUSED \
         ECONNRESET EDEADLK EDEADLOCK EDESTADDRREQ EDOTDOT EDQUOT EEXIST EFAULT EHOSTDOWN \
         EHOSTUNREACH EHWPOISON EIDRM EINPROGRESS EIO EISCONN EISDIR EISNAM EKEYEXPIRED EKEYREJECTED \
         EKEYREVOKED EL2HLT EL2NSYNC EL3HLT EL3RST ELIBACC ELIBBAD ELIBEXEC ELIBMAX ELIBSCN ELNRNG \
         ELOOP EMEDIUMTYPE EMFILE EMLINK EMSGSIZE EMULTIHOP ENAMETOOLONG ENAVAIL ENETDOWN ENETRESET \
         ENETUNREACH ENFILE ENOANO ENOBUFS ENOCSI ENODATA ENODEV ENOEXEC ENOKEY ENOLCK ENOLINK \
         ENOMEDIUM ENOMSG ENONET ENOPKG ENOPROTOOPT ENOSPC ENOSR ENOSTR ENOTBLK ENOTCONN ENOTDIR \
         ENOTEMPTY ENOTNAM ENOTRECOVERABLE ENOTSOCK ENOTSUP ENOTTY ENOTUNIQ ENXIO EOPNOTSUPP \
         EOVERFLOW EOWNERDEAD EPERM EPFNOSUPPORT EPIPE EPROTO EPROTONOSUPPORT EPROTOTYPE EREMCHG \
         EREMOTE EREMOTEIO ERESTART ERFKILL EROFS ESHUTDOWN ESOCKTNOSUPPORT ESPIPE ESRCH ESRMNT \
         ESTALE ESTRPIPE ETIME ETIMEDOUT ETOOMANYREFS ETXTBSY EUCLEAN EUNATCH EUSERS EWOULDBLOCK \
         EXDEV EXFULL",
    ),
    (
        "limits.h",
        "\
         AIO_PRIO_DELTA_MAX BC_BASE_MAX BC_DIM_MAX BC_SCALE_MAX BC_STRING_MAX CHARCLASS_NAME_MAX \
         COLL_WEIGHTS_MAX DELAYTIMER_MAX EXPR_NEST_MAX HOST_NAME_MAX LINE_MAX LOGIN_NAME_MAX \
         MAX_CANON MAX_INPUT MB_LEN_MAX MQ_PRIO_MAX NAME_MAX NGROUPS_MAX PATH_MAX PIPE_BUF \
         PTHREAD_DESTRUCTOR_ITERATIONS PTHREAD_KEYS_MAX PTHREAD_STACK_MIN RE_DUP_MAX RTSIG_MAX \
         SEM_VALUE_MAX SSIZE_MAX TTY_NAME_MAX XATTR_LIST_MAX XATTR_NAME_MAX XATTR_SIZE_MAX",
    ),
    (
        "locale.h",
        "\
         LC_ADDRESS LC_ADDRESS_MASK LC_ALL_MASK LC_GLOBAL_LOCALE LC_IDENTIFICATION \
         LC_IDENTIFICATION_MASK LC_MEASUREMENT LC_MEASUREMENT_MASK LC_NAME LC_NAME_MASK LC_PAPER \
         LC_PAPER_MASK LC_TELEPHONE LC_TELEPHONE_MASK",
    ),
    (
        "math.h",
        "\
         FP_ILOGB0 FP_ILOGBNAN FP_INFINITE FP_NAN FP_NORMAL FP_SUBNORMAL FP_ZERO HUGE_VALL \
         MATH_ERREXCEPT MATH_ERRNO fpclassify isgreater isgreaterequal isless islessequal \
         islessgreater isnormal isunordered math_errhandling signbit",
    ),
    (
        "pthread.h",
        "\
         CLOCKS_PER_SEC CLOCK_BOOTTIME CLOCK_BOOTTIME_ALARM CLOCK_MONOTONIC CLOCK_MONOTONIC_COARSE \
         CLOCK_MONOTONIC_RAW CLOCK_PROCESS_CPUTIME_ID CLOCK_REALTIME CLOCK_REALTIME_ALARM \
         CLOCK_REALTIME_COARSE CLOCK_TAI CLOCK_THREAD_CPUTIME_ID NULL PTHREAD_BARRIER_SERIAL_THREAD \
         PTHREAD_CANCELED PTHREAD_CANCEL_ASYNCHRONOUS PTHREAD_CANCEL_DEFERRED PTHREAD_CANCEL_DISABLE \
         PTHREAD_CANCEL_ENABLE PTHREAD_COND_INITIALIZER PTHREAD_CREATE_DETACHED \
         PTHREAD_CREATE_JOINABLE PTHREAD_EXPLICIT_SCHED PTHREAD_INHERIT_SCHED \
         PTHREAD_MUTEX_INITIALIZER PTHREAD_ONCE_INIT PTHREAD_PROCESS_PRIVATE PTHREAD_PROCESS_SHARED \
         PTHREAD_RWLOCK_INITIALIZER PTHREAD_SCOPE_PROCESS PTHREAD_SCOPE_SYSTEM SCHED_FIFO SCHED_OTHER \
         SCHED_RR TIMER_ABSTIME TIME_UTC pthread_cleanup_pop pthread_cleanup_push sched_priority",
    ),
    (
        "stdarg.h",
        "\
         va_arg va_copy va_end va_start",
    ),
    (
        "stdatomic.h",
        "\
         NULL ATOMIC_BOOL_LOCK_FREE ATOMIC_CHAR16_T_LOCK_FREE ATOMIC_CHAR32_T_LOCK_FREE \
         ATOMIC_CHAR_LOCK_FREE ATOMIC_FLAG_INIT ATOMIC_INT_LOCK_FREE ATOMIC_LLONG_LOCK_FREE \
         ATOMIC_LONG_LOCK_FREE ATOMIC_POINTER_LOCK_FREE ATOMIC_SHORT_LOCK_FREE ATOMIC_VAR_INIT \
         ATOMIC_WCHAR_T_LOCK_FREE atomic_compare_exchange_strong \
         atomic_compare_exchange_strong_explicit atomic_compare_exchange_weak \
         atomic_compare_exchange_weak_explicit atomic_exchange atomic_exchange_explicit \
         atomic_fetch_add atomic_fetch_add_explicit atomic_fetch_and atomic_fetch_and_explicit \
         atomic_fetch_or atomic_fetch_or_explicit atomic_fetch_sub atomic_fetch_sub_explicit \
         atomic_fetch_xor atomic_fetch_xor_explicit atomic_flag_clear atomic_flag_clear_explicit \
         atomic_flag_test_and_set atomic_flag_test_and_set_explicit atomic_init atomic_is_lock_free \
         atomic_load atomic_load_explicit atomic_signal_fence atomic_store atomic_store_explicit \
         atomic_thread_fence kill_dependency",
    ),
    (
        "stdbool.h",
        "\
         bool false true",
    ),
    (
        "stddef.h",
        "\
         offsetof",
    ),
    (
        "stdint.h",
        "\
         INT16_C INT16_MAX INT16_MIN INT32_C INT32_MAX INT32_MIN INT64_C INT64_MAX INT64_MIN INT8_C \
         INT8_MAX INT8_MIN INTMAX_C INTMAX_MAX INTMAX_MIN INTPTR_MAX INTPTR_MIN INT_FAST16_MAX \
         INT_FAST16_MIN INT_FAST32_MAX INT_FAST32_MIN INT_FAST64_MAX INT_FAST64_MIN INT_FAST8_MAX \
         INT_FAST8_MIN INT_LEAST16_MAX INT_LEAST16_MIN INT_LEAST32_MAX INT_LEAST32_MIN \
         INT_LEAST64_MAX INT_LEAST64_MIN INT_LEAST8_MAX INT_LEAST8_MIN PTRDIFF_MAX PTRDIFF_MIN \
         SIG_ATOMIC_MAX SIG_ATOMIC_MIN SIZE_MAX UINT16_C UINT16_MAX UINT32_C UINT32_MAX UINT64_C \
         UINT64_MAX UINT8_C UINT8_MAX UINTMAX_C UINTMAX_MAX UINTPTR_MAX UINT_FAST16_MAX \
         UINT_FAST32_MAX UINT_FAST64_MAX UINT_FAST8_MAX UINT_LEAST16_MAX UINT_LEAST32_MAX \
         UINT_LEAST64_MAX UINT_LEAST8_MAX WCHAR_MAX WCHAR_MIN WINT_MAX WINT_MIN",
    ),
    (
        "stdio.h",
        "\
         BUFSIZ EOF FILENAME_MAX FOPEN_MAX L_ctermid L_tmpnam SEEK_CUR SEEK_END SEEK_SET TMP_MAX \
         _IOFBF _IOLBF _IONBF stderr stdin",
    ),
    (
        "stdlib.h",
        "\
         EXIT_FAILURE EXIT_SUCCESS MB_CUR_MAX RAND_MAX WCONTINUED WEXITED WEXITSTATUS WIFCONTINUED \
         WIFEXITED WIFSIGNALED WIFSTOPPED WNOHANG WNOWAIT WSTOPPED WSTOPSIG WTERMSIG WUNTRACED",
    ),
    (
        "unistd.h",
        "\
         F_OK NULL R_OK SEEK_CUR SEEK_END SEEK_SET W_OK X_OK",
    ),
];

/// Headers whose macros another header defines too: C11 7.8 for
/// `<inttypes.h>`, and Clang's `<stdatomic.h>`.
const INCLUDED_HEADERS: &[(&str, &str)] = &[
    ("inttypes.h", "stdint.h"),
    ("stdatomic.h", "stddef.h"),
    ("stdatomic.h", "stdint.h"),
];

/// Where a compiler gets the definition of the standard macro `name`, when
/// it does have one: `included` says which system headers have been read.
pub(super) fn standard_macro_origin(name: &str, included: impl Fn(&str) -> bool) -> Option<String> {
    let lists = |names: &str| names.split_ascii_whitespace().any(|listed| listed == name);
    if lists(PREDEFINED) {
        return Some("C compilers define it".to_string());
    }
    let from = |header: &str| {
        HEADER_MACROS
            .iter()
            .any(|&(listed, names)| listed == header && lists(names))
            || match header {
                "inttypes.h" => is_format_macro(name),
                "limits.h" => is_posix_constant(name, &["_POSIX_", "_POSIX2_"]),
                "unistd.h" => is_posix_constant(
                    name,
                    &["_POSIX_", "_POSIX2_", "_XOPEN_", "_SC_", "_PC_", "_CS_"],
                ),
                _ => false,
            }
    };
    super::system_headers::modeled_header_names(super::target::CTarget::X86_64LinuxUserspace)
        .iter()
        .find(|&&header| {
            included(header)
                && (from(header)
                    || INCLUDED_HEADERS
                        .iter()
                        .any(|&(outer, inner)| outer == header && from(inner)))
        })
        .map(|header| format!("the standard `<{header}>` defines it"))
}

/// `PRId32`, `SCNuLEAST8` and the rest of C11 7.8.1.
fn is_format_macro(name: &str) -> bool {
    let conversions = [("PRI", "diouxX"), ("SCN", "dioux")];
    conversions.iter().any(|(prefix, letters)| {
        name.strip_prefix(prefix)
            .and_then(|rest| rest.strip_prefix(|letter| letters.contains(letter)))
            .is_some_and(|width| {
                let bits = width
                    .strip_prefix("LEAST")
                    .or_else(|| width.strip_prefix("FAST"))
                    .unwrap_or(width);
                matches!(bits, "8" | "16" | "32" | "64") || matches!(width, "MAX" | "PTR")
            })
    })
}

/// The POSIX constants, by the prefixes POSIX reserves for them. A program
/// defines the `_SOURCE` names itself.
fn is_posix_constant(name: &str, prefixes: &[&str]) -> bool {
    !name.ends_with("_SOURCE") && prefixes.iter().any(|prefix| name.starts_with(prefix))
}

/// Standard macros with one value on x86-64 Linux, whatever the C library:
/// C11 7.20 and 7.18 with the LP64 types, and the POSIX minimums.
const VALUES: &[(&str, &[(&str, &str)])] = &[
    (
        "stdint.h",
        &[
            ("INT16_MAX", "(32767)"),
            ("INT16_MIN", "(-32767-1)"),
            ("INT32_MAX", "(2147483647)"),
            ("INT32_MIN", "(-2147483647-1)"),
            ("INT64_MAX", "(9223372036854775807L)"),
            ("INT64_MIN", "(-9223372036854775807L -1)"),
            ("INT8_MAX", "(127)"),
            ("INT8_MIN", "(-128)"),
            ("INTMAX_MAX", "(9223372036854775807L)"),
            ("INTMAX_MIN", "(-9223372036854775807L -1)"),
            ("INTPTR_MAX", "(9223372036854775807L)"),
            ("INTPTR_MIN", "(-9223372036854775807L-1)"),
            ("INT_FAST64_MAX", "(9223372036854775807L)"),
            ("INT_FAST64_MIN", "(-9223372036854775807L -1)"),
            ("INT_FAST8_MAX", "(127)"),
            ("INT_FAST8_MIN", "(-128)"),
            ("INT_LEAST16_MAX", "(32767)"),
            ("INT_LEAST16_MIN", "(-32767-1)"),
            ("INT_LEAST32_MAX", "(2147483647)"),
            ("INT_LEAST32_MIN", "(-2147483647-1)"),
            ("INT_LEAST64_MAX", "(9223372036854775807L)"),
            ("INT_LEAST64_MIN", "(-9223372036854775807L -1)"),
            ("INT_LEAST8_MAX", "(127)"),
            ("INT_LEAST8_MIN", "(-128)"),
            ("PTRDIFF_MAX", "(9223372036854775807L)"),
            ("PTRDIFF_MIN", "(-9223372036854775807L-1)"),
            ("SIG_ATOMIC_MAX", "(2147483647)"),
            ("SIG_ATOMIC_MIN", "(-2147483647-1)"),
            ("SIZE_MAX", "(18446744073709551615UL)"),
            ("UINT16_MAX", "(65535)"),
            ("UINT32_MAX", "(4294967295U)"),
            ("UINT64_MAX", "(18446744073709551615UL)"),
            ("UINT8_MAX", "(255)"),
            ("UINTMAX_MAX", "(18446744073709551615UL)"),
            ("UINTPTR_MAX", "(18446744073709551615UL)"),
            ("UINT_FAST64_MAX", "(18446744073709551615UL)"),
            ("UINT_FAST8_MAX", "(255)"),
            ("UINT_LEAST16_MAX", "(65535)"),
            ("UINT_LEAST32_MAX", "(4294967295U)"),
            ("UINT_LEAST64_MAX", "(18446744073709551615UL)"),
            ("UINT_LEAST8_MAX", "(255)"),
            ("WCHAR_MAX", "0x7fffffff"),
            ("WCHAR_MIN", "(-0x7fffffff - 1)"),
            ("WINT_MAX", "(4294967295u)"),
            ("WINT_MIN", "(0u)"),
        ],
    ),
    (
        "limits.h",
        &[
            ("_POSIX2_BC_BASE_MAX", "99"),
            ("_POSIX2_BC_DIM_MAX", "2048"),
            ("_POSIX2_BC_SCALE_MAX", "99"),
            ("_POSIX2_BC_STRING_MAX", "1000"),
            ("_POSIX2_CHARCLASS_NAME_MAX", "14"),
            ("_POSIX2_COLL_WEIGHTS_MAX", "2"),
            ("_POSIX2_EXPR_NEST_MAX", "32"),
            ("_POSIX2_LINE_MAX", "2048"),
            ("_POSIX2_RE_DUP_MAX", "255"),
            ("_POSIX_AIO_LISTIO_MAX", "2"),
            ("_POSIX_AIO_MAX", "1"),
            ("_POSIX_ARG_MAX", "4096"),
            ("_POSIX_CHILD_MAX", "25"),
            ("_POSIX_CLOCKRES_MIN", "20000000"),
            ("_POSIX_DELAYTIMER_MAX", "32"),
            ("_POSIX_HOST_NAME_MAX", "255"),
            ("_POSIX_LINK_MAX", "8"),
            ("_POSIX_LOGIN_NAME_MAX", "9"),
            ("_POSIX_MAX_CANON", "255"),
            ("_POSIX_MAX_INPUT", "255"),
            ("_POSIX_MQ_OPEN_MAX", "8"),
            ("_POSIX_MQ_PRIO_MAX", "32"),
            ("_POSIX_NAME_MAX", "14"),
            ("_POSIX_NGROUPS_MAX", "8"),
            ("_POSIX_OPEN_MAX", "20"),
            ("_POSIX_PATH_MAX", "256"),
            ("_POSIX_PIPE_BUF", "512"),
            ("_POSIX_RE_DUP_MAX", "255"),
            ("_POSIX_RTSIG_MAX", "8"),
            ("_POSIX_SEM_NSEMS_MAX", "256"),
            ("_POSIX_SEM_VALUE_MAX", "32767"),
            ("_POSIX_SIGQUEUE_MAX", "32"),
            ("_POSIX_SSIZE_MAX", "32767"),
            ("_POSIX_STREAM_MAX", "8"),
            ("_POSIX_SYMLINK_MAX", "255"),
            ("_POSIX_SYMLOOP_MAX", "8"),
            ("_POSIX_THREAD_DESTRUCTOR_ITERATIONS", "4"),
            ("_POSIX_THREAD_KEYS_MAX", "128"),
            ("_POSIX_THREAD_THREADS_MAX", "64"),
            ("_POSIX_TIMER_MAX", "32"),
            ("_POSIX_TTY_NAME_MAX", "9"),
            ("_POSIX_TZNAME_MAX", "6"),
        ],
    ),
    (
        "stdbool.h",
        &[
            ("true", "1"),
            ("false", "0"),
            ("__bool_true_false_are_defined", "1"),
        ],
    ),
];

/// The macros of `header`, or of a standard header it includes, that Click
/// gives their value.
pub(super) fn standard_values(header: &str) -> impl Iterator<Item = (&'static str, &'static str)> {
    VALUES
        .iter()
        .filter(move |(listed, _)| {
            *listed == header || header == "inttypes.h" && *listed == "stdint.h"
        })
        .flat_map(|(_, values)| values.iter().copied())
}

/// What a compiler import's copy of `header` adds to the direct
/// preprocessor's text: the values above, the C11 7.18 `bool`, and the C11
/// 7.20.4 constant macros, which need `##`.
pub(super) fn import_definitions(header: &str) -> String {
    let mut text = String::new();
    let mut define = |name: &str, rest: &str| {
        text.push_str(&format!("#undef {name}\n#define {name}{rest}\n"));
    };
    for (name, value) in standard_values(header) {
        define(name, &format!(" {value}"));
    }
    if header == "stdbool.h" {
        define("bool", " _Bool");
    }
    if matches!(header, "stdint.h" | "inttypes.h") {
        for (name, suffix) in CONSTANT_MACROS {
            define(name, &format!("(c) c{suffix}"));
        }
    }
    // Changes the header's digest, so a capture made before tests of the
    // macros it omits were refused is prepared again.
    if HEADER_MACROS.iter().any(|&(listed, _)| listed == header) || header == "unistd.h" {
        text.push_str("/* A test of a standard macro omitted here is refused. */\n");
    }
    text
}

const CONSTANT_MACROS: &[(&str, &str)] = &[
    ("INT8_C", ""),
    ("INT16_C", ""),
    ("INT32_C", ""),
    ("INT64_C", " ## L"),
    ("INTMAX_C", " ## L"),
    ("UINT8_C", ""),
    ("UINT16_C", ""),
    ("UINT32_C", " ## U"),
    ("UINT64_C", " ## UL"),
    ("UINTMAX_C", " ## UL"),
];
