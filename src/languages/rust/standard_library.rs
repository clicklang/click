//! The contracts Click supplies for the Rust core methods an import calls.
//! They are knowns, as an `fn` contract is. The `Vec`, slice,
//! slice-iterator, `ChunksExact`, `Option::unwrap` and `Result::unwrap`
//! methods are generic `fn` blocks in `library/rust/core.interface.click`,
//! written out at each instance as a sidecar's generic functions are. The
//! integer methods are one-line `fn` contracts in
//! `library/rust/integers.interface.click`, `u32::min`, each stating its result with
//! the library's specification function of the same path. This file keeps
//! only the name tables.
use super::schema::RustExport;
use std::collections::BTreeSet;

/// The `core_method` of `<[T]>::swap`, whose contract states its effect on
/// the slice rather than a result.
pub(super) const SLICE_SWAP: &str = "slice::swap";

/// The `core_method` of `<[T]>::split_at`, whose contract states the pair
/// of subslices it returns.
pub(super) const SLICE_SPLIT_AT: &str = "slice::split_at";

/// The `core_method` of `<[T]>::split_at_mut`, whose contract states the
/// pair of mutable subslices it returns.
pub(super) const SLICE_SPLIT_AT_MUT: &str = "slice::split_at_mut";

/// The prefix of the `core_method` of each `Vec` method, `Vec::push`.
pub(super) const VEC: &str = "Vec::";

/// The Click library file that states the core methods it models as
/// generic `fn` blocks over their type parameters, and the type resources of
/// the core types, `type Box<T> { ... }`.
const CORE_LIBRARY: &str = include_str!("../../../library/rust/core.interface.click");

/// The library text declaring the Rust core types' type resources.
pub(crate) fn type_resource_library() -> &'static str {
    CORE_LIBRARY
}

/// The core methods the Click library states as generic functions: the path
/// of each library generic function and its file. A core method whose
/// importer name is one of these paths with type arguments is an instance of
/// that function, written out at the types its name carries, `Vec::push<u32>`
/// of `Vec::push<T>`.
const LIBRARY_FUNCTIONS: &[(&[&str], &str)] = &[
    (&["Vec", "new"], CORE_LIBRARY),
    (&["Vec", "with_capacity"], CORE_LIBRARY),
    (&["Vec", "push"], CORE_LIBRARY),
    (&["Vec", "len"], CORE_LIBRARY),
    (&["Vec", "index"], CORE_LIBRARY),
    (&["slice", "swap"], CORE_LIBRARY),
    (&["slice", "split_at"], CORE_LIBRARY),
    (&["slice", "split_at_mut"], CORE_LIBRARY),
    (&["Option", "unwrap"], CORE_LIBRARY),
    (&["Option", "expect"], CORE_LIBRARY),
    (&["Option", "unwrap_or"], CORE_LIBRARY),
    (&["Option", "take"], CORE_LIBRARY),
    (&["Result", "unwrap"], CORE_LIBRARY),
    (&["Result", "expect"], CORE_LIBRARY),
    (&["Result", "unwrap_or"], CORE_LIBRARY),
    (&["Box", "new"], CORE_LIBRARY),
    (&["Box", "drop"], CORE_LIBRARY),
    (&["mem", "drop"], CORE_LIBRARY),
];

/// The `core_method` of `Box::new`, which moves a value into a new box.
pub(super) const BOX_NEW: &str = "Box::new";

/// The `core_method` of a box's free, `<Box<T> as Drop>::drop`.
pub(super) const BOX_DROP: &str = "Box::drop";

/// The `core_method` of `core::mem::drop`, the abstract drop of a value.
pub(super) const MEM_DROP: &str = "mem::drop";

/// The importer name of the library's `Box` function `method` at the crate
/// struct `record`, `Box::new<R>`.
pub(super) fn box_function(method: &str, record: &str) -> String {
    let (ty, name) = method.split_once("::").expect("a `Box::` method");
    let mut function = super::names::qualified_name([ty, name]);
    super::names::push_type_argument(&mut function, record);
    function
}

/// The Click library file that states the integer core methods, one
/// single-line `fn` per method and type, `u32::min`.
const INTEGER_LIBRARY: &str = include_str!("../../../library/rust/integers.interface.click");

/// The integer types whose core methods [`INTEGER_LIBRARY`] states.
const INTEGER_TYPES: &[&str] = &[
    "i8", "i16", "i32", "i64", "isize", "u8", "u16", "u32", "u64", "usize",
];

/// The integer core methods [`INTEGER_LIBRARY`] states at each type of
/// [`INTEGER_TYPES`], `unsigned_abs` at the signed types only.
const INTEGER_METHODS: &[&str] = &[
    "min",
    "max",
    "wrapping_add",
    "wrapping_sub",
    "wrapping_mul",
    "saturating_add",
    "saturating_sub",
    "checked_add",
    "checked_sub",
    "abs_diff",
    "unsigned_abs",
];

/// The library contract of the integer core method whose importer name is
/// `name`, `u32::min`: its `fn` line in [`INTEGER_LIBRARY`]. Only
/// the methods an import calls are appended, since a contract at a type
/// the import never names, `Option<i8>`, would not resolve.
fn integer_contract(name: &str) -> Option<&'static str> {
    let (ty, method) = INTEGER_TYPES.iter().find_map(|ty| {
        INTEGER_METHODS
            .iter()
            .find(|method| super::names::qualified_name([*ty, **method]) == name)
            .map(|method| (*ty, *method))
    })?;
    let head = format!("fn {ty}::{method}(");
    INTEGER_LIBRARY.lines().find(|line| line.starts_with(&head))
}

/// The Click library file that states the `str` core methods, one
/// single-line `fn` per method, `str::len`.
const STR_LIBRARY: &str = include_str!("../../../library/rust/str.interface.click");

/// The `str` core methods [`STR_LIBRARY`] states, with each one's result.
const STR_METHODS: &[(&str, super::schema::Type)] = &[
    ("eq", super::schema::Type::Bool),
    ("ne", super::schema::Type::Bool),
    ("len", super::schema::Type::Usize),
    ("is_empty", super::schema::Type::Bool),
    ("is_char_boundary", super::schema::Type::Bool),
    (
        "as_bytes",
        super::schema::Type::ByteSlice { mutable: false },
    ),
];

/// The result type of the `str` core method `method`, when the library
/// states it.
pub(super) fn str_method_result(method: &str) -> Option<super::schema::Type> {
    STR_METHODS
        .iter()
        .find(|(name, _)| *name == method)
        .map(|(_, result)| result.clone())
}

/// The library contract of the `str` core method whose importer name is
/// `name`, `str::len`: its `fn` line in [`STR_LIBRARY`].
fn str_contract(name: &str) -> Option<&'static str> {
    let method = STR_METHODS
        .iter()
        .map(|(method, _)| *method)
        .chain([
            "split_at",
            "index",
            "index_from",
            "index_to",
            "index_full",
            "index_inclusive",
            "index_to_inclusive",
        ])
        .find(|method| super::names::qualified_name(["str", method]) == name)?;
    let head = format!("fn str::{method}(");
    STR_LIBRARY.lines().find(|line| line.starts_with(&head))
}

/// The library generic function the core method `function` is an instance
/// of, by importer name, with the library file stating it.
fn library_function(function: &super::schema::Function) -> Option<(String, &'static str)> {
    function.core_method.as_ref()?;
    let (generic, arguments) = super::names::split_type_arguments(&function.name);
    if arguments.is_empty() {
        return None;
    }
    LIBRARY_FUNCTIONS
        .iter()
        .find(|(path, _)| super::names::path_name(path) == generic)
        .map(|(_, library)| (generic, *library))
}

/// The library generic function a core method is an instance of, by
/// importer name ([`library_function`]).
pub(super) fn library_generic(function: &super::schema::Function) -> Option<String> {
    library_function(function).map(|(generic, _)| generic)
}

/// Whether `generic`, a function's importer name, is a Click library
/// generic function: no import has it, only the instances its calls name,
/// so its block is dropped once they are written out.
pub(crate) fn is_library_generic(generic: &str) -> bool {
    LIBRARY_FUNCTIONS
        .iter()
        .any(|(path, _)| super::names::path_name(path) == generic)
}

/// The `core_method` of `Result::unwrap` and `Result::expect`, which Rust
/// panics on at `Err`.
pub(super) const RESULT_UNWRAP: &str = "result::unwrap";

/// The `core_method` of `Result::unwrap_or`.
pub(super) const RESULT_UNWRAP_OR: &str = "click::rust::result::unwrap_or";

/// The `core_method` of `Option::unwrap` and `Option::expect`, which Rust
/// panics on at `None`.
pub(super) const OPTION_UNWRAP: &str = "option::unwrap";

/// The `core_method` of `Option::take`, which moves an option out of its
/// place and leaves `None`.
pub(super) const OPTION_TAKE: &str = "option::take";

/// The `fn` contracts of the core methods `export` calls, with the
/// name of each function they declare: the Click library files stating the
/// library's generic functions an import's core methods are instances of,
/// and the library line of each integer method an import calls.
pub(super) fn contracts(export: &RustExport) -> (String, BTreeSet<String>) {
    let mut source = String::new();
    let mut models = BTreeSet::new();
    let mut libraries = Vec::new();
    for function in &export.functions {
        let Some(specification) = &function.core_method else {
            continue;
        };
        // A library function's instance is written out from its file.
        if let Some((_, library)) = library_function(function) {
            models.insert(function.name.clone());
            if !libraries.contains(&library) {
                libraries.push(library);
            }
            continue;
        }
        // An integer method's contract is its line of the library's.
        let contract = integer_contract(&function.name)
            .or_else(|| str_contract(&function.name))
            .unwrap_or_else(|| panic!("core method `{specification}` has no library contract"));
        source.push('\n');
        source.push_str(contract);
        source.push('\n');
        models.insert(function.name.clone());
    }
    source.push_str(&libraries.concat());
    (source, models)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::languages::rust::schema::{Function, Place, Span, Type};
    use std::collections::BTreeSet;

    /// The library's core-method module of each integer type.
    const MODULES: &[(&str, bool, &str)] = &[
        ("i8", true, include_str!("../../../library/rust/i8.click")),
        ("i16", true, include_str!("../../../library/rust/i16.click")),
        ("i32", true, include_str!("../../../library/rust/i32.click")),
        ("i64", true, include_str!("../../../library/rust/i64.click")),
        (
            "isize",
            true,
            include_str!("../../../library/rust/isize.click"),
        ),
        ("u8", false, include_str!("../../../library/rust/u8.click")),
        (
            "u16",
            false,
            include_str!("../../../library/rust/u16.click"),
        ),
        (
            "u32",
            false,
            include_str!("../../../library/rust/u32.click"),
        ),
        (
            "u64",
            false,
            include_str!("../../../library/rust/u64.click"),
        ),
        (
            "usize",
            false,
            include_str!("../../../library/rust/usize.click"),
        ),
    ];

    fn functions(source: &str) -> BTreeSet<&str> {
        source
            .lines()
            .filter_map(|line| line.strip_prefix("function "))
            .map(|rest| rest.split('(').next().unwrap())
            .collect()
    }

    #[test]
    fn every_integer_type_has_the_same_core_methods() {
        let unsigned = functions(MODULES[5].2);
        for (name, signed, source) in MODULES {
            let mut expected = unsigned.clone();
            if *signed {
                expected.insert("unsigned_abs");
            }
            assert_eq!(functions(source), expected, "{name}");
        }
    }

    /// Each integer method the name table maps has exactly one one-line
    /// contract in the library file, and the file states no other.
    #[test]
    fn every_integer_method_has_one_library_line() {
        let mut expected = BTreeSet::new();
        for (ty, signed, _) in MODULES {
            for method in INTEGER_METHODS {
                if *method == "unsigned_abs" && !signed {
                    continue;
                }
                let name = super::super::names::qualified_name([*ty, *method]);
                let line = integer_contract(&name).unwrap_or_else(|| panic!("{ty}::{method}"));
                assert!(line.ends_with(" }"), "{line}");
                assert!(
                    line.contains(&format!("ensures result == click::rust::{ty}::{method}(")),
                    "{line}"
                );
                expected.insert(line);
            }
        }
        let declared = INTEGER_LIBRARY
            .lines()
            .filter(|line| line.starts_with("fn "))
            .collect::<BTreeSet<_>>();
        assert_eq!(declared, expected);
    }

    #[test]
    fn a_core_method_contract_is_its_library_line() {
        let span = Span { line: 1, column: 1 };
        let place = |name: &str| Place {
            name: name.into(),
            value_type: Type::U32,
            span: span.clone(),
        };
        let export = RustExport {
            schema: super::super::schema::SCHEMA,
            compiler_commit: String::new(),
            target: String::new(),
            edition: String::new(),
            overflow_checks: true,
            panic: String::new(),
            mir_opt_level: 0,
            logical_source: String::new(),
            records: vec![],
            enums: vec![],
            functions: vec![Function {
                sites: Vec::new(),
                name: "__rust_q_I3_u32_I11_checked_add".into(),
                return_type: Type::Enum {
                    name: "Option<u32>".into(),
                },
                parameters: vec![place("a"), place("b")],
                body: vec![],
                mir: None,
                external: true,
                captures: 0,
                implements: None,
                instance_of: None,
                core_method: Some("click::rust::u32::checked_add".into()),
                span,
            }],
        };
        let (source, models) = contracts(&export);
        assert_eq!(
            source,
            "\nfn u32::checked_add(a: u32, b: u32) -> Option<u32> { \
             ensures result == click::rust::u32::checked_add(a, b); }\n"
        );
        assert_eq!(
            models,
            BTreeSet::from(["__rust_q_I3_u32_I11_checked_add".to_string()])
        );
    }
}
