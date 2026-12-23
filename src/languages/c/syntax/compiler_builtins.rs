//! Library functions that GCC or Clang substitutes for a program's own.
//!
//! Each entry was seen in a build: GCC 13.3 or Clang 18.1 for x86-64 Linux, at
//! one of -O0, -O1, -O2, -O3 and -Os, did not run the body of an external
//! definition with this name and type as written. The candidates were the
//! names and types in each compiler's "conflicting types for built-in
//! function" diagnostics and the names Clang's optimizer knows. The library
//! catalog refuses its own functions, such as `strlen`, before this table is
//! read. `putchar` is here because a call to `printf` may run it. The other
//! candidates either ran their own bodies in every build, such as `lgamma`, or
//! have a type no Click definition can have, such as `fabsl`.
use super::{CFunctionHeader, InterfaceType};

/// Functions by signature: the result, then the parameters, by machine class.
/// `i` and `l` are 32-bit and 64-bit integers of either signedness, `f` and
/// `d` are `float` and `double`, `p` is any pointer, and `v` is `void`. GCC
/// disregards signedness: it replaces `unsigned abs(int)` too.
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
        "atan2 copysign drem fdim fmax fmin fmod hypot nextafter pow remainder \
         scalb",
    ),
    ("dddd", "fma"),
    ("dddp", "remquo"),
    ("ddi", "ldexp scalbn"),
    ("ddl", "scalbln"),
    ("ddp", "frexp gamma_r lgamma_r modf"),
    ("did", "jn yn"),
    ("dp", "nan"),
    (
        "ff",
        "acosf acoshf asinf asinhf atanf atanhf cbrtf ceilf cosf coshf erfcf erff \
         exp10f exp2f expf expm1f fabsf floorf j0f j1f log10f log1pf log2f logbf \
         logf nearbyintf pow10f rintf roundevenf roundf significandf sinf sinhf \
         sqrtf tanf tanhf tgammaf truncf y0f y1f",
    ),
    (
        "fff",
        "atan2f copysignf dremf fdimf fmaxf fminf fmodf hypotf nextafterf powf \
         remainderf scalbf",
    ),
    ("ffff", "fmaf"),
    ("fffp", "remquof"),
    ("ffi", "ldexpf scalbnf"),
    ("ffl", "scalblnf"),
    ("ffp", "frexpf gammaf_r lgammaf_r modff"),
    ("fif", "jnf ynf"),
    ("fp", "nanf"),
    ("i", "fegetround"),
    ("id", "finite ilogb isinf isnan signbit"),
    ("if", "finitef ilogbf isinff isnanf signbitf"),
    (
        "ii",
        "abs ffs ffsl isalnum isalpha isascii isblank iscntrl isdigit isgraph \
         islower isprint ispunct isspace isupper iswalnum iswalpha iswblank \
         iswcntrl iswdigit iswgraph iswlower iswprint iswpunct iswspace iswupper \
         iswxdigit isxdigit putchar toascii tolower toupper towlower towupper",
    ),
    ("iip", "fputc fputc_unlocked putc putc_unlocked"),
    ("il", "ffsimax ffsl ffsll"),
    ("ip", "atoi puts puts_unlocked"),
    ("ipll", "posix_memalign"),
    ("ipp", "fputs fputs_unlocked strcasecmp wcscmp"),
    ("ippl", "bcmp strncasecmp strncmp wcsncmp wmemcmp"),
    ("ld", "llrint llround lrint lround"),
    ("lf", "llrintf llroundf lrintf lroundf"),
    ("ll", "imaxabs labs llabs"),
    ("lp", "atol atoll wcslen"),
    ("lpl", "strnlen"),
    ("lpllp", "fwrite fwrite_unlocked"),
    ("lpp", "strcspn strspn"),
    ("lppi", "strtol strtoll strtoul strtoull"),
    ("lppl", "strlcpy"),
    ("pl", "alloca"),
    ("pll", "aligned_alloc"),
    ("pp", "gettext strdup"),
    ("ppi", "index rindex strchr strrchr"),
    ("ppil", "memchr memrchr"),
    ("ppl", "strndup"),
    ("ppp", "stpcpy strcat strcpy strpbrk strstr"),
    ("pppil", "memccpy"),
    ("pppl", "memmove mempcpy stpncpy strncat strncpy"),
    ("vdpp", "sincos"),
    ("vfpp", "sincosf"),
    ("vpl", "bzero"),
    ("vppl", "bcopy"),
];

/// Clang takes a function of one of these names never to return, whatever its
/// type.
const NEVER_RETURN: &[&str] = &["_Exit", "_exit", "abort", "exit"];

fn class(interface_type: InterfaceType) -> char {
    match interface_type {
        InterfaceType::Int32 | InterfaceType::UInt32 => 'i',
        InterfaceType::Int64(_) | InterfaceType::UInt64(_) => 'l',
        InterfaceType::Float32 => 'f',
        InterfaceType::Float64 => 'd',
        InterfaceType::Void => 'v',
        InterfaceType::Pointer(_) => 'p',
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
    let untyped = NEVER_RETURN.iter().map(|name| format!("*:{name}"));
    typed.chain(untyped).collect::<Vec<_>>().join(" ")
}

/// Whether a compiler may not run the body of an external definition with
/// this header as written.
pub(super) fn substituted(header: &CFunctionHeader) -> bool {
    let name = header.source_name.as_str();
    if NEVER_RETURN.contains(&name) {
        return true;
    }
    let signature = std::iter::once(header.return_type)
        .chain(header.parameters.iter().map(|p| p.interface_type))
        .map(class)
        .collect::<String>();
    FUNCTIONS
        .iter()
        .filter(|(candidate, _)| *candidate == signature)
        .any(|(_, names)| names.split_whitespace().any(|candidate| candidate == name))
}
