//! The fixed C prototypes reserved by Click and the interfaces they select.
//! Native types retain distinctions such as plain char and the rank of size_t
//! that the Click signature alone cannot express.
use super::{CFunctionHeader, InterfaceType, LongRank};

/// A type in the C prototype of a standard-library function Click specifies.
/// Every target is LP64, so `size_t` is `unsigned long`, Click's `uint64`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum LibraryType {
    Void,
    Int,
    IntPointer,
    Float,
    Double,
    SizeT,
    VoidPointer,
    ConstVoidPointer,
    ConstCharPointer,
}

impl LibraryType {
    /// Whether a declared type is this one. Plain `char` is distinct from
    /// `signed char` and `unsigned char`, and a pointee's qualifiers are part
    /// of a pointer's type; a parameter's own top-level qualifiers are not
    /// (C11 6.7.6.3p15).
    fn matches(
        self,
        interface_type: InterfaceType,
        pointee_constant: bool,
        pointee_volatile: bool,
        nominal: bool,
    ) -> bool {
        if nominal || pointee_volatile {
            return false;
        }
        match self {
            Self::Void => interface_type == InterfaceType::Void,
            Self::Int => interface_type == InterfaceType::Int32,
            Self::IntPointer => interface_type == InterfaceType::Int32Pointer && !pointee_constant,
            Self::Float => interface_type == InterfaceType::Float32,
            Self::Double => interface_type == InterfaceType::Float64,
            // `size_t` is `unsigned long`, never `unsigned long long`.
            Self::SizeT => interface_type == InterfaceType::UInt64(LongRank::Long),
            Self::VoidPointer => interface_type == InterfaceType::VoidPointer && !pointee_constant,
            Self::ConstVoidPointer => {
                interface_type == InterfaceType::VoidPointer && pointee_constant
            }
            Self::ConstCharPointer => {
                matches!(interface_type, InterfaceType::CharPointer(_)) && pointee_constant
            }
        }
    }
}

pub(super) struct Prototype {
    pub(super) name: &'static str,
    pub(super) declaration: &'static str,
    return_type: LibraryType,
    parameters: &'static [LibraryType],
}

const fn function(
    name: &'static str,
    declaration: &'static str,
    return_type: LibraryType,
    parameters: &'static [LibraryType],
) -> Prototype {
    Prototype {
        name,
        declaration,
        return_type,
        parameters,
    }
}

impl Prototype {
    pub(super) fn compatible(&self, header: &CFunctionHeader) -> bool {
        if header.variadic
            || header.opaque_signature
            || !self.return_type.matches(
                header.return_type,
                header.return_pointee_constant,
                false,
                header.return_struct_name.is_some() || header.return_pointer_struct_name.is_some(),
            )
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
                    .zip(self.parameters)
                    .all(|(parameter, expected)| {
                        !parameter.reference
                            && expected.matches(
                                parameter.interface_type,
                                parameter.pointee_constant,
                                parameter.pointee_volatile,
                                parameter.struct_name.is_some()
                                    || parameter.union_name.is_some()
                                    || parameter.function_pointer_signature.is_some(),
                            )
                    })
    }
}

// These operations are lowered to heap effects. Use the same names when
// recognizing the calls and reporting their model assumptions.
pub(crate) mod allocator {
    use super::{LibraryType::*, Prototype, function};

    pub(crate) const MALLOC: &str = "malloc";
    pub(crate) const CALLOC: &str = "calloc";
    pub(crate) const REALLOC: &str = "realloc";
    pub(crate) const FREE: &str = "free";

    pub(super) const FUNCTIONS: &[Prototype] = &[
        function(MALLOC, "void *malloc(size_t size)", VoidPointer, &[SizeT]),
        function(
            CALLOC,
            "void *calloc(size_t count, size_t size)",
            VoidPointer,
            &[SizeT, SizeT],
        ),
        function(
            REALLOC,
            "void *realloc(void *pointer, size_t size)",
            VoidPointer,
            &[VoidPointer, SizeT],
        ),
        function(FREE, "void free(void *pointer)", Void, &[VoidPointer]),
    ];

    pub(crate) fn named(name: &str) -> Option<&'static str> {
        FUNCTIONS.iter().find(|f| f.name == name).map(|f| f.name)
    }
}

pub(super) struct Library {
    pub(super) header: &'static str,
    pub(super) module: Option<&'static str>,
    functions: &'static [Prototype],
}

const LIBRARIES: &[Library] = {
    use LibraryType::*;
    &[
        Library {
            header: "string.h",
            module: Some("library/c/string.interface.click"),
            functions: &[
                function(
                    "memcpy",
                    "void *memcpy(void *dest, const void *src, size_t n)",
                    VoidPointer,
                    &[VoidPointer, ConstVoidPointer, SizeT],
                ),
                function(
                    "memcmp",
                    "int memcmp(const void *s1, const void *s2, size_t n)",
                    Int,
                    &[ConstVoidPointer, ConstVoidPointer, SizeT],
                ),
                function(
                    "memset",
                    "void *memset(void *s, int c, size_t n)",
                    VoidPointer,
                    &[VoidPointer, Int, SizeT],
                ),
                function(
                    "strcmp",
                    "int strcmp(const char *s1, const char *s2)",
                    Int,
                    &[ConstCharPointer, ConstCharPointer],
                ),
                function(
                    "strlen",
                    "size_t strlen(const char *s)",
                    SizeT,
                    &[ConstCharPointer],
                ),
            ],
        },
        Library {
            header: "stdlib.h",
            module: None,
            functions: allocator::FUNCTIONS,
        },
        Library {
            header: "assert.h",
            module: Some("library/c/assert.interface.click"),
            functions: &[function(
                "__builtin_abort",
                "void __builtin_abort(void)",
                Void,
                &[],
            )],
        },
        Library {
            header: "errno.h",
            module: Some("library/c/errno.interface.click"),
            functions: &[function(
                "__errno_location",
                "int *__errno_location(void)",
                IntPointer,
                &[],
            )],
        },
        Library {
            header: "math.h",
            module: Some("library/c/math.interface.click"),
            functions: &[
                function("fabs", "double fabs(double x)", Double, &[Double]),
                function("fabsf", "float fabsf(float x)", Float, &[Float]),
                function(
                    "__builtin_isinf_sign",
                    "int __builtin_isinf_sign(double x)",
                    Int,
                    &[Double],
                ),
            ],
        },
    ]
};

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

pub(crate) fn library_contract_module(header: &CFunctionHeader) -> Option<&'static str> {
    declared(header)?.0.module
}

pub(crate) fn library_contract_module_named(name: &str) -> Option<&'static str> {
    lookup(|candidate| candidate == name)?.0.module
}

#[test]
fn catalog_declarations_match_their_native_types_and_select_the_same_module_as_calls() {
    let mut names = std::collections::BTreeSet::new();
    for library in LIBRARIES {
        for function in library.functions {
            let name = function.name;
            assert!(names.insert(name), "duplicate library function {name}");
            let source = format!("typedef unsigned long size_t; {};", function.declaration);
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
