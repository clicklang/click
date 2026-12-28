//! Library functions that GCC or Clang takes a program's own function for.
//!
//! A compiler recognizes these by name and lowered type. It may replace a call
//! to one with its own code, or keep the call and assume what the library's
//! function does: that `remove` reads its string and does not keep the pointer,
//! so a value the program's own `remove(struct node *)` stored is not reloaded.
//! Either way the body as written is not what a call does.
//!
//! The table holds what GCC 13.3 and Clang 18.1 for x86-64 Linux were seen to
//! do at -O0 to -O3 and -Os. `docs/internals/compiler-library-names.md` says how
//! to measure it again. The other candidates ran their own bodies in every
//! build, such as `lgamma`, or have a type no Click definition can have.
use super::{CFunctionHeader, InterfaceType};

/// Functions by signature: the result, then the parameters, by machine class.
/// `i` and `l` are 32-bit and 64-bit integers of either signedness, `f` and
/// `d` are `float` and `double`, `e` is either of those, `p` is any pointer,
/// and `v` is `void`.
const FUNCTIONS: &[(&str, &str)] = &[
    (
        "dd",
        "acos acosh asin asinh atan atanh cbrt ceil cos cosh erf erfc exp exp10 \
         exp2 expm1 fabs floor j0 j1 log log10 log1p log2 logb nearbyint pow10 \
         rint round roundeven significand sin sinh sqrt tan tanh tgamma trunc y0 \
         y1",
    ),
    (
        "ddd",
        "atan2 copysign drem fdim fmax fmaxf fmaxl fmin fminf fminl fmod hypot \
         nextafter pow remainder scalb",
    ),
    ("dddd", "fma"),
    ("dddp", "remquo"),
    ("ddi", "ldexp scalbn"),
    ("ddl", "scalbln"),
    ("ddp", "frexp gamma_r lgamma_r modf"),
    ("did", "jn yn"),
    ("dp", "atof nan"),
    ("dpp", "strtod"),
    (
        "ee",
        "acoshl acosl asinhl asinl atanhl atanl cbrtl ceill coshl cosl exp2l expl \
         expm1l fabsl floorl log10l log1pl log2l logbl logl nearbyintl rintl \
         roundl sinhl sinl sqrtl tanhl tanl truncl",
    ),
    ("eee", "atan2l copysignl fmodl powl"),
    ("eep", "frexpl modfl"),
    ("epp", "strtold"),
    (
        "ff",
        "acosf acoshf asinf asinhf atanf atanhf cbrtf ceilf cosf coshf erfcf erff \
         exp10f exp2f expf expm1f fabsf floorf j0f j1f log10f log1pf log2f logbf \
         logf nearbyintf pow10f rintf roundevenf roundf significandf sinf sinhf \
         sqrtf tanf tanhf tgammaf truncf y0f y1f",
    ),
    (
        "fff",
        "atan2f copysignf dremf fdimf fmax fmaxf fmaxl fmin fminf fminl fmodf \
         hypotf nextafterf powf remainderf scalbf",
    ),
    ("ffff", "fmaf"),
    ("fffp", "remquof"),
    ("ffi", "ldexpf scalbnf"),
    ("ffl", "scalblnf"),
    ("ffp", "frexpf gammaf_r lgammaf_r modff"),
    ("fif", "jnf ynf"),
    ("fp", "nanf"),
    ("fpp", "strtof"),
    ("i", "fegetround"),
    ("id", "finite ilogb isinf isnan signbit"),
    ("if", "finitef ilogbf isinff isnanf signbitf"),
    (
        "ii",
        "abs ffs ffsl htonl isalnum isalpha isascii isblank iscntrl isdigit \
         isgraph islower isprint ispunct isspace isupper iswalnum iswalpha \
         iswblank iswcntrl iswdigit iswgraph iswlower iswprint iswpunct iswspace \
         iswupper iswxdigit isxdigit labs ntohl toascii tolower toupper towlower \
         towupper",
    ),
    (
        "iip",
        "_IO_putc fputc_unlocked fstat fstat64 fstatvfs fstatvfs64 getitimer putc \
         putc_unlocked ungetc",
    ),
    ("iipp", "setitimer"),
    ("il", "ffsimax ffsl ffsll"),
    (
        "ip",
        "_IO_getc atoi atol closedir fclose feof ferror fflush fgetc \
         fgetc_unlocked fileno ftell ftello ftrylockfile getc getc_unlocked \
         mktime pclose puts_unlocked remove rmdir system times uname unlink \
         unsetenv",
    ),
    ("ipi", "access chmod mkdir"),
    ("ipii", "chown fseek fseeko lchown"),
    ("ipil", "chown lchown"),
    ("ipl", "chmod getlogin_r mkdir"),
    ("ipli", "chown fseek fseeko fseeko64 lchown"),
    ("ipll", "chown lchown posix_memalign"),
    ("iplpp", "vsnprintf"),
    (
        "ipp",
        "fgetpos fputs_unlocked fsetpos gettimeofday lstat lstat64 rename stat \
         stat64 statvfs statvfs64 strcasecmp strcmp strcoll utime utimes vprintf \
         vscanf wcscmp",
    ),
    ("ippi", "strtol strtoul"),
    ("ippil", "setvbuf"),
    ("ippl", "memcmp strncasecmp strncmp wcsncmp wmemcmp"),
    ("ippp", "vfprintf vfscanf vsprintf vsscanf"),
    ("ld", "llrint llround lrint lround"),
    ("lf", "llrintf llroundf lrintf lroundf"),
    ("lipl", "read write"),
    ("lipli", "pread pwrite"),
    ("lipll", "pread pwrite"),
    ("ll", "imaxabs labs llabs"),
    ("lp", "atol atoll ftell ftello ftello64 mktime times wcslen"),
    ("lpl", "strnlen"),
    ("lpllp", "fread fread_unlocked fwrite_unlocked"),
    ("lpp", "strcspn strspn"),
    ("lppi", "strtol strtoll strtoul strtoull"),
    ("lppl", "readlink strlcpy strxfrm"),
    ("p", "tmpfile tmpfile64"),
    ("pip", "fdopen"),
    ("pl", "alloca malloc valloc"),
    ("pll", "aligned_alloc memalign"),
    (
        "pp",
        "__strdup ctermid getenv getpwnam gettext opendir strdup",
    ),
    ("ppi", "index rindex strchr strrchr"),
    ("ppil", "memchr memrchr memset"),
    ("ppill", "__memset_chk"),
    ("ppip", "fgets fgets_unlocked"),
    ("ppl", "__strndup realloc reallocf strndup"),
    (
        "ppp",
        "fopen fopen64 popen realpath stpcpy strcat strpbrk strstr strtok",
    ),
    ("pppil", "memccpy"),
    ("pppl", "memcpy memmove mempcpy stpncpy strncat strncpy"),
    ("pppll", "__memcpy_chk"),
    ("pppp", "__strtok_r strtok_r"),
    ("vdpp", "sincos"),
    ("vfpp", "sincosf"),
    ("vp", "clearerr flockfile free funlockfile perror rewind"),
    ("vpl", "bzero"),
    ("vpllp", "qsort"),
    ("vpp", "setbuf"),
    ("vppl", "bcopy"),
];

/// Names refused at any type. Clang takes the first group never to return. The
/// compilers themselves call the second: `puts` and `putchar` for `printf`,
/// `fputc`, `fputs` and `fwrite` for `fprintf`, `strcpy` for `snprintf`, `bcmp`
/// for `memcmp`, `calloc` for `malloc` and `memset`, `strlen` for a loop.
pub(super) const ANY_TYPE: &[&str] = &[
    "_Exit", "_exit", "abort", "exit", //
    "bcmp", "calloc", "fputc", "fputs", "fwrite", "putchar", "puts", "strcpy", "strlen",
];

fn class(interface_type: InterfaceType) -> char {
    match interface_type {
        InterfaceType::Int32 | InterfaceType::UInt32 => 'i',
        InterfaceType::Int64(_) | InterfaceType::UInt64(_) => 'l',
        InterfaceType::Float32 => 'f',
        InterfaceType::Float64 => 'd',
        InterfaceType::Void => 'v',
        InterfaceType::Pointer(_) => 'p',
        InterfaceType::Struct(_) | InterfaceType::Union(_) => 's',
        _ => '?',
    }
}

/// The table for the C++ exporter: `signature:name`, separated by spaces, with
/// `*` for any signature.
pub(crate) fn signed_names() -> String {
    let typed = FUNCTIONS.iter().flat_map(|(signature, names)| {
        names
            .split_whitespace()
            .map(move |name| format!("{signature}:{name}"))
    });
    let untyped = ANY_TYPE.iter().map(|name| format!("*:{name}"));
    typed.chain(untyped).collect::<Vec<_>>().join(" ")
}

/// Whether a function of these parameter classes can have a table entry's
/// parameters once lowered. A record passed by value, `s`, becomes nothing, one
/// or two scalars, or a pointer to a copy.
fn parameters_fit(entry: &[u8], actual: &[u8]) -> bool {
    match actual.split_first() {
        None => entry.is_empty(),
        Some((b's', rest)) => {
            (0..=entry.len().min(2)).any(|taken| parameters_fit(&entry[taken..], rest))
        }
        Some((class, rest)) => entry.split_first().is_some_and(|(expected, others)| {
            (expected == class || *expected == b'e' && matches!(class, b'f' | b'd'))
                && parameters_fit(others, rest)
        }),
    }
}

/// Whether a function of this signature can have a table entry's signature
/// once lowered. A record result is a scalar, or is returned through a pointer
/// passed before the parameters.
fn fits(entry: &str, actual: &str) -> bool {
    let (entry, actual) = (entry.as_bytes(), actual.as_bytes());
    if actual[0] == b's' {
        return match entry {
            [b'v', b'p', parameters @ ..] => parameters_fit(parameters, &actual[1..]),
            [b'v', ..] => false,
            _ => parameters_fit(&entry[1..], &actual[1..]),
        };
    }
    parameters_fit(&entry[..1], &actual[..1]) && parameters_fit(&entry[1..], &actual[1..])
}

/// Whether a compiler may not run the body of an external definition with
/// this header as written.
pub(super) fn substituted(header: &CFunctionHeader) -> bool {
    let name = header.source_name.as_str();
    if ANY_TYPE.contains(&name) {
        return true;
    }
    let signature = std::iter::once(header.return_type)
        .chain(header.parameters.iter().map(|p| p.interface_type))
        .map(class)
        .collect::<String>();
    FUNCTIONS
        .iter()
        .filter(|(_, names)| names.split_whitespace().any(|candidate| candidate == name))
        .any(|(entry, _)| fits(entry, &signature))
}

/// Whether a `static` function of a refused name is the program's own to both
/// compilers. Clang also replaces calls to a `static` `sqrt`, `labs` or
/// `strdup`, and GCC's own calls to `puts` reach a `static` one in the file.
pub(super) fn safe_when_static(name: &str) -> bool {
    let takes_a_pointer = |signature: &str| signature[1..].contains('p');
    !ANY_TYPE.contains(&name)
        && !name.ends_with("strdup")
        && !name.ends_with("strndup")
        && FUNCTIONS.iter().any(|(signature, names)| {
            takes_a_pointer(signature) && names.split_whitespace().any(|known| known == name)
        })
}

/// Whether GCC and Clang call this function for ordinary object copies, clears
/// and comparisons, which run even a `static` one in the same file.
pub(super) fn called_implicitly(name: &str) -> bool {
    matches!(name, "memcpy" | "memmove" | "memset" | "memcmp")
}

/// What a message about a refused definition of `name` adds to "rename it".
/// Compilers call the excluded names themselves, and those calls can reach a
/// `static` one in the same file.
pub(super) fn static_advice(name: &str) -> &'static str {
    if ANY_TYPE.contains(&name) || called_implicitly(name) {
        ""
    } else {
        ", or give it internal linkage with `static`"
    }
}

/// The other unmangled names that Rust 1.98.1's precompiled `std` for x86-64
/// Linux imports, besides reserved ones such as `_Unwind_Resume`.
const RUST_STD_IMPORTS: &str = "accept4 bind chdir chroot clock_gettime clock_nanosleep close connect \
    copy_file_range dirfd dl_iterate_phdr dlsym dup dup2 environ execvp fchmod \
    fchown fcntl fdatasync fdopendir flock fork freeaddrinfo fstatat64 fsync \
    ftruncate64 futimens gai_strerror getaddrinfo getauxval getcwd gethostname \
    getpeername getpid getppid getpwuid_r getrandom getsockname getsockopt \
    gettid getuid gnu_get_libc_version ioctl kill killpg linkat listen lseek64 \
    mkfifo mmap64 mprotect munmap open64 openat64 pause pidfd_getpid \
    pidfd_spawnp pipe2 poll posix_spawn_file_actions_addchdir \
    posix_spawn_file_actions_addchdir_np posix_spawn_file_actions_adddup2 \
    posix_spawn_file_actions_destroy posix_spawn_file_actions_init \
    posix_spawnattr_destroy posix_spawnattr_init posix_spawnattr_setflags \
    posix_spawnattr_setpgroup posix_spawnattr_setsigdefault posix_spawnp pread64 \
    preadv pthread_attr_destroy pthread_attr_getguardsize pthread_attr_getstack \
    pthread_attr_init pthread_attr_setstacksize pthread_create pthread_detach \
    pthread_getattr_np pthread_join pthread_key_create pthread_key_delete \
    pthread_self pthread_setname_np pthread_setspecific pwrite64 pwritev \
    readdir64 readv recv recvfrom recvmsg rust_eh_personality sched_getaffinity \
    sched_yield send sendfile64 sendmsg sendto setenv setgid setgroups setpgid \
    setsid setsockopt setuid shutdown sigaction sigaddset sigaltstack \
    sigemptyset signal socket socketpair splice statx symlink syscall sysconf \
    unlinkat utimensat waitid waitpid writev";

/// Whether a Rust function linked under this name takes calls that its crate
/// does not write: the compiler's, for a copy or a comparison, or `std`'s.
pub(crate) fn takes_unwritten_calls(symbol: &str) -> bool {
    let reserved = symbol.strip_prefix('_').is_some_and(|rest| {
        rest.starts_with(|first: char| first == '_' || first.is_ascii_uppercase())
    });
    let listed = |names: &str| names.split_whitespace().any(|name| name == symbol);
    reserved
        || matches!(symbol, "main" | "_start" | "_init" | "_fini")
        || ANY_TYPE.contains(&symbol)
        || FUNCTIONS.iter().any(|(_, names)| listed(names))
        || listed(RUST_STD_IMPORTS)
}
