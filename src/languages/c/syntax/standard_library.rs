//! The fixed C prototypes reserved by Click and the interfaces they select.
//! Native types retain distinctions such as plain char and the rank of size_t
//! that the Click signature alone cannot express.
use super::{CFunctionHeader, CallbackParameter, InterfaceType, LongRank, PlainChar};
use std::sync::LazyLock;

pub(super) struct Prototype {
    pub(super) name: &'static str,
    pub(super) declaration: &'static str,
    return_type: InterfaceType,
    parameters: Vec<CallbackParameter>,
    /// A C generic operation is supplied by its header. A hand-written
    /// prototype or a bare call cannot stand in for that projection.
    header_only: bool,
}

fn function(
    name: &'static str,
    declaration: &'static str,
    return_type: InterfaceType,
    parameters: Vec<CallbackParameter>,
) -> Prototype {
    Prototype {
        name,
        declaration,
        return_type,
        parameters,
        header_only: false,
    }
}

impl Prototype {
    pub(super) fn compatible(&self, header: &CFunctionHeader) -> bool {
        if header.variadic
            || header.opaque_signature
            || self.return_type != header.return_type
            || header.return_pointee_constant
        {
            return false;
        }
        // A declaration without a prototype is compatible with a prototype
        // whose parameter types are unchanged by the default argument
        // promotions, as each library prototype's are (C11 6.7.6.3p15).
        header.empty_parameter_list
            || header.parameters.len() == self.parameters.len()
                && header
                    .parameters
                    .iter()
                    .zip(&self.parameters)
                    .all(|(parameter, expected)| {
                        // Plain char follows the target's signedness. Neither
                        // signed char nor unsigned char is plain char.
                        let actual = parameter.interface_type;
                        let declared = expected.interface_type();
                        let same_type = actual == declared
                            || matches!(
                                (actual.pointee(), declared.pointee()),
                                (Some(InterfaceType::Char(_)), Some(InterfaceType::Char(_)))
                            );
                        !parameter.reference
                            && !parameter.pointee_volatile
                            && parameter.pointee_constant == expected.pointee_is_constant()
                            && same_type
                    })
    }
}

// These operations are lowered to heap effects. Use the same names when
// recognizing the calls and reporting their model assumptions.
pub mod allocator {

    pub const MALLOC: &str = "malloc";
    pub const CALLOC: &str = "calloc";
    pub(crate) const REALLOC: &str = "realloc";
    pub const FREE: &str = "free";

    pub fn named(name: &str) -> Option<&'static str> {
        let (library, prototype) = super::lookup(|candidate| candidate == name)?;
        library.module.is_none().then_some(prototype.name)
    }
}

pub(super) struct Library {
    pub(super) header: &'static str,
    pub(super) module: Option<&'static str>,
    functions: Vec<Prototype>,
}

// The catalog uses the same types and qualifiers as an imported signature.
// Initialize it once, after the interned pointer constructors are available.
static LIBRARIES: LazyLock<[Library; 8]> = LazyLock::new(|| {
    use InterfaceType::{Float32, Float64, Int32, UInt64, Void};
    use allocator::{CALLOC, FREE, MALLOC, REALLOC};
    let arg = |ty| CallbackParameter::new(ty, false);
    let read_only = |ty: InterfaceType| CallbackParameter::new(ty.ptr(), true);
    let size_t = UInt64(LongRank::Long);
    let char = InterfaceType::Char(PlainChar::Signed);
    // `locale_t`, by the tag its header gives it.
    let locale = InterfaceType::struct_type("__locale_struct").ptr();
    [
        Library {
            header: "string.h",
            module: Some("library/c/string.interface.click"),
            functions: vec![
                function(
                    "memcpy",
                    "void *memcpy(void *dest, const void *src, size_t n)",
                    Void.ptr(),
                    vec![arg(Void.ptr()), read_only(Void), arg(size_t)],
                ),
                function(
                    "memmove",
                    "void *memmove(void *dest, const void *src, size_t n)",
                    Void.ptr(),
                    vec![arg(Void.ptr()), read_only(Void), arg(size_t)],
                ),
                function(
                    "memcmp",
                    "int memcmp(const void *s1, const void *s2, size_t n)",
                    Int32,
                    vec![read_only(Void), read_only(Void), arg(size_t)],
                ),
                function(
                    "memset",
                    "void *memset(void *s, int c, size_t n)",
                    Void.ptr(),
                    vec![arg(Void.ptr()), arg(Int32), arg(size_t)],
                ),
                function(
                    "strcmp",
                    "int strcmp(const char *s1, const char *s2)",
                    Int32,
                    vec![
                        read_only(InterfaceType::Char(PlainChar::Signed)),
                        read_only(InterfaceType::Char(PlainChar::Signed)),
                    ],
                ),
                function(
                    "strlen",
                    "size_t strlen(const char *s)",
                    size_t,
                    vec![read_only(InterfaceType::Char(PlainChar::Signed))],
                ),
            ],
        },
        Library {
            header: "strings.h",
            module: Some("library/c/strings.interface.click"),
            functions: vec![function(
                "strncasecmp",
                "int strncasecmp(const char *s1, const char *s2, size_t n)",
                Int32,
                vec![read_only(char), read_only(char), arg(size_t)],
            )],
        },
        Library {
            header: "locale.h",
            module: Some("library/c/locale.interface.click"),
            functions: vec![
                function(
                    "setlocale",
                    "char *setlocale(int category, const char *name)",
                    char.ptr(),
                    vec![arg(Int32), read_only(char)],
                ),
                function(
                    "newlocale",
                    "struct __locale_struct *newlocale(int category_mask, const char *name, struct __locale_struct *base)",
                    locale,
                    vec![arg(Int32), read_only(char), arg(locale)],
                ),
                function(
                    "duplocale",
                    "struct __locale_struct *duplocale(struct __locale_struct *locale)",
                    locale,
                    vec![arg(locale)],
                ),
                function(
                    "freelocale",
                    "void freelocale(struct __locale_struct *locale)",
                    Void,
                    vec![arg(locale)],
                ),
            ],
        },
        Library {
            header: "stdlib.h",
            module: None,
            functions: vec![
                function(
                    MALLOC,
                    "void *malloc(size_t size)",
                    Void.ptr(),
                    vec![arg(size_t)],
                ),
                function(
                    CALLOC,
                    "void *calloc(size_t count, size_t size)",
                    Void.ptr(),
                    vec![arg(size_t), arg(size_t)],
                ),
                function(
                    REALLOC,
                    "void *realloc(void *pointer, size_t size)",
                    Void.ptr(),
                    vec![arg(Void.ptr()), arg(size_t)],
                ),
                function(
                    FREE,
                    "void free(void *pointer)",
                    Void,
                    vec![arg(Void.ptr())],
                ),
            ],
        },
        Library {
            header: "assert.h",
            module: Some("library/c/assert.interface.click"),
            functions: vec![function(
                "__builtin_abort",
                "void __builtin_abort(void)",
                Void,
                vec![],
            )],
        },
        Library {
            header: "errno.h",
            module: Some("library/c/errno.interface.click"),
            functions: vec![function(
                "__errno_location",
                "int *__errno_location(void)",
                Int32.ptr(),
                vec![],
            )],
        },
        Library {
            header: "stdatomic.h",
            module: Some("library/c/stdatomic.interface.click"),
            functions: vec![Prototype {
                name: "atomic_exchange",
                declaration: "int atomic_exchange(atomic_int *object, int desired)",
                return_type: Int32,
                parameters: vec![
                    arg(InterfaceType::union_type("__click_atomic_int").ptr()),
                    arg(Int32),
                ],
                header_only: true,
            }],
        },
        Library {
            header: "math.h",
            module: Some("library/c/math.interface.click"),
            functions: vec![
                function("fabs", "double fabs(double x)", Float64, vec![arg(Float64)]),
                function("fabsf", "float fabsf(float x)", Float32, vec![arg(Float32)]),
                function(
                    "__builtin_isinf_sign",
                    "int __builtin_isinf_sign(double x)",
                    Int32,
                    vec![arg(Float64)],
                ),
            ],
        },
    ]
});

fn lookup(matches: impl Fn(&str) -> bool) -> Option<(&'static Library, &'static Prototype)> {
    LIBRARIES.iter().find_map(|library| {
        library
            .functions
            .iter()
            .find(|f| matches(f.name))
            .map(|f| (library, f))
    })
}

/// External declarations reserve both their C name and their linked symbol.
pub(super) fn declared(header: &CFunctionHeader) -> Option<(&'static Library, &'static Prototype)> {
    if header.internal_linkage {
        return None;
    }
    lookup(|name| name == header.linkage_name() || name == header.source_name)
}

/// Whether every call that meets the function's Click contract keeps the
/// attribute's promise, so that its declaration may carry the attribute.
pub(super) fn implies(header: &CFunctionHeader, attribute: &str) -> bool {
    declared(header).is_some_and(|(_, function)| {
        function.compatible(header)
            && match function.name {
                "memcpy" | "memmove" | "memset" | "memcmp" | "strcmp" | "strlen"
                | "strncasecmp" => attribute == "nonnull",
                "fabs" | "fabsf" | "__errno_location" => attribute == "const",
                "__builtin_abort" => attribute == "noreturn",
                _ => false,
            }
    })
}

/// Whether a library function that Click specifies, a function compilers call
/// themselves, or a standard stream links by this name.
pub(super) fn reserves_symbol(name: &str) -> bool {
    matches!(name, "stdin" | "stdout" | "stderr")
        || super::compiler_builtins::ANY_TYPE.contains(&name)
        || lookup(|candidate| candidate == name).is_some()
}

pub fn library_contract_module(header: &CFunctionHeader) -> Option<&'static str> {
    declared(header)?.0.module
}

pub fn required_library_header(name: &str) -> Option<&'static str> {
    let (library, prototype) = lookup(|candidate| candidate == name)?;
    prototype.header_only.then_some(library.header)
}

pub fn library_contract_module_named(name: &str) -> Option<&'static str> {
    lookup(|candidate| candidate == name)?.0.module
}

#[test]
fn catalog_declarations_match_their_native_types_and_select_the_same_module_as_calls() {
    let mut names = std::collections::BTreeSet::new();
    for library in LIBRARIES.iter() {
        for function in &library.functions {
            let name = function.name;
            assert!(names.insert(name), "duplicate library function {name}");
            let source = if function.header_only {
                include_str!("../modeled_stdatomic.h").replace("#pragma once", "")
            } else {
                format!("typedef unsigned long size_t; {};", function.declaration)
            };
            let unit = super::Parser::new(&source, super::CAbi::SUPPORTED)
                .and_then(|parser| parser.parse_translation_unit())
                .unwrap_or_else(|error| panic!("{name}: {error}"));
            let header = &unit.function_declarations[name];
            assert_eq!(library_contract_module(header), library.module, "{name}");
            assert_eq!(
                library_contract_module_named(name),
                library.module,
                "{name}"
            );
            assert_eq!(
                allocator::named(name).is_some(),
                library.module.is_none(),
                "{name}"
            );
        }
    }
}
