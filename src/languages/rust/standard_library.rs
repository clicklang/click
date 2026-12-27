//! The contracts Click supplies for the Rust core methods an import calls.
//! They are knowns, as an `fn` contract is. The `Vec`, slice,
//! slice-iterator, `ChunksExact`, `Option::unwrap` and `Result::unwrap`
//! methods are generic `fn` blocks in `library/rust/core.interface.click`
//! and `library/rust/index.interface.click`,
//! written out at each instance as a sidecar's generic functions are. The
//! integer methods are one-line `fn` contracts in
//! `library/rust/integers.interface.click`, `u32::min`, each stating its result with
//! the library's specification function of the same path. This file keeps
//! the generic paths and indexes concrete methods by their declared names.
pub(super) mod concrete;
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

const BORROWED_LIBRARY: &str = include_str!("../../../library/rust/borrowed.interface.click");
const INDEX_LIBRARY: &str = include_str!("../../../library/rust/index.interface.click");

/// The library text declaring the Rust core types' type resources.
pub fn type_resource_library() -> &'static str {
    CORE_LIBRARY
}

/// The core methods the Click library states as generic functions: the path
/// of each library generic function and its file. A core method whose
/// importer name is one of these paths with type arguments is an instance of
/// that function, written out at the types its name carries, `Vec::push<u32>`
/// of `Vec::push<T>`.
const LIBRARY_FUNCTIONS: &[(&[&str], &str)] = &[
    (&["SliceRef", "split_at"], BORROWED_LIBRARY),
    (&["SliceRef", "split_at", "on_expiry"], BORROWED_LIBRARY),
    (&["SliceRef", "split_at", "end_half"], BORROWED_LIBRARY),
    (&["SliceMut", "split_at_mut"], BORROWED_LIBRARY),
    (&["SliceMut", "split_at_mut", "on_expiry"], BORROWED_LIBRARY),
    (&["SliceMut", "split_at_mut", "end_half"], BORROWED_LIBRARY),
    (&["Vec", "split_at", "end_half"], BORROWED_LIBRARY),
    (&["Vec", "split_at_mut", "end_half"], BORROWED_LIBRARY),
    (&["Vec", "split_at", "half"], BORROWED_LIBRARY),
    (&["Vec", "split_at", "half", "on_expiry"], BORROWED_LIBRARY),
    (&["Vec", "split_at_mut", "half"], BORROWED_LIBRARY),
    (
        &["Vec", "split_at_mut", "half", "on_expiry"],
        BORROWED_LIBRARY,
    ),
    (&["Vec", "split_at"], BORROWED_LIBRARY),
    (&["Vec", "split_at", "on_expiry"], BORROWED_LIBRARY),
    (&["Vec", "split_at_mut"], BORROWED_LIBRARY),
    (&["Vec", "split_at_mut", "on_expiry"], BORROWED_LIBRARY),
    (&["SliceRef", "index"], BORROWED_LIBRARY),
    (&["SliceRef", "index", "on_expiry"], BORROWED_LIBRARY),
    (&["SliceMut", "index_mut"], BORROWED_LIBRARY),
    (&["SliceMut", "index_mut", "on_expiry"], BORROWED_LIBRARY),
    (&["Vec", "get"], BORROWED_LIBRARY),
    (&["Vec", "get", "on_expiry"], BORROWED_LIBRARY),
    (&["Vec", "get_mut"], BORROWED_LIBRARY),
    (&["Vec", "get_mut", "on_expiry"], BORROWED_LIBRARY),
    (&["Vec", "first_mut"], BORROWED_LIBRARY),
    (&["Vec", "first_mut", "on_expiry"], BORROWED_LIBRARY),
    (&["Vec", "last_mut"], BORROWED_LIBRARY),
    (&["Vec", "last_mut", "on_expiry"], BORROWED_LIBRARY),
    (&["Vec", "first"], BORROWED_LIBRARY),
    (&["Vec", "first", "on_expiry"], BORROWED_LIBRARY),
    (&["Vec", "last"], BORROWED_LIBRARY),
    (&["Vec", "last", "on_expiry"], BORROWED_LIBRARY),
    (&["Vec", "deref"], BORROWED_LIBRARY),
    (&["Vec", "deref", "on_expiry"], BORROWED_LIBRARY),
    (&["Vec", "deref_mut"], BORROWED_LIBRARY),
    (&["Vec", "deref_mut", "on_expiry"], BORROWED_LIBRARY),
    (&["slice", "iter"], BORROWED_LIBRARY),
    (&["slice", "iter_mut"], BORROWED_LIBRARY),
    (&["Iter", "into_iter"], BORROWED_LIBRARY),
    (&["IterMut", "into_iter"], BORROWED_LIBRARY),
    (&["Iter", "next"], BORROWED_LIBRARY),
    (&["Iter", "next", "on_expiry"], BORROWED_LIBRARY),
    (&["IterMut", "next"], BORROWED_LIBRARY),
    (&["IterMut", "next", "on_expiry"], BORROWED_LIBRARY),
    (&["Vec", "new"], CORE_LIBRARY),
    (&["Vec", "with_capacity"], CORE_LIBRARY),
    (&["Vec", "push"], CORE_LIBRARY),
    (&["Vec", "pop"], CORE_LIBRARY),
    (&["Vec", "remove"], CORE_LIBRARY),
    (&["Vec", "len"], CORE_LIBRARY),
    (&["Vec", "index"], INDEX_LIBRARY),
    (&["Vec", "index", "on_expiry"], INDEX_LIBRARY),
    (&["Vec", "index_mut"], INDEX_LIBRARY),
    (&["Vec", "index_mut", "on_expiry"], INDEX_LIBRARY),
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
    (&["mem", "swap"], CORE_LIBRARY),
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

const STR_LIBRARY: &str = include_str!("../../../library/rust/str.interface.click");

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

/// A library operation returning a reference can also declare the
/// transition at the end of that loan. Only a resolved library instance
/// can have a companion. A similarly named crate item has no effect.
pub(super) fn on_expiry(function: &super::schema::Function) -> Option<String> {
    let mut companion = library_generic(function)?;
    super::names::push_path_segment(&mut companion, "on_expiry");
    if !is_library_generic(&companion) {
        return None;
    }
    for argument in super::names::split_type_arguments(&function.name).1 {
        super::names::push_type_argument(&mut companion, &argument);
    }
    Some(companion)
}

/// These resolved library operations change the handle while preserving
/// the single loan of their receiver.
pub(super) fn forwards_range(function: &super::schema::Function) -> bool {
    matches!(
        function.core_method.as_deref(),
        Some("slice::iter" | "slice::iter_mut" | "Iter::into_iter" | "IterMut::into_iter")
    )
}

/// A range can be forwarded as a different handle (slice to iterator).
/// Its expiry uses the captured receiver, independent of the handle.
pub(super) fn expiry_uses_slot(function: &super::schema::Function) -> bool {
    !matches!(function.return_type, super::schema::Type::Borrowed { .. })
        || matches!(
            function.core_method.as_deref(),
            Some("Vec::split_at::half" | "Vec::split_at_mut::half")
        )
}

/// The expiry of a detached result cannot use its receiver's address.
/// Both the result and any receiver snapshot survive moves of the receiver.
pub(super) fn detached_result(function: &super::schema::Function) -> bool {
    matches!(
        function.core_method.as_deref(),
        Some("Iter::next" | "IterMut::next")
    )
}

/// The last contract input comes from the parent loan, not the MIR.
/// A child write must observe the current vector, including sibling writes.
pub(super) fn backing_input(function: &super::schema::Function) -> Option<&super::schema::Type> {
    if matches!(
        function.core_method.as_deref(),
        Some("SliceMut::index_mut" | "SliceMut::split_at_mut")
    ) {
        Some(&function.parameters.last()?.value_type)
    } else {
        None
    }
}

/// Additional parameter in the library ABI for a detached loan which
/// updates its backing. It is the original, already captured receiver.
pub(super) fn expiry_backing(function: &super::schema::Function) -> Option<super::schema::Type> {
    use super::schema::Type;
    if function.core_method.as_deref() != Some("IterMut::next") {
        return None;
    }
    let Type::Reference { pointee, .. } = &function.parameters.first()?.value_type else {
        return None;
    };
    let Type::Borrowed { element, .. } = pointee.as_ref() else {
        return None;
    };
    Some(Type::Reference {
        mutable: true,
        pointee: Box::new(Type::Vec {
            element: element.clone(),
        }),
    })
}

/// A loan of a mutable receiver suspends the receiver's value. Pass the
/// value saved before the call to the companion as its last argument.
/// This is an observation, so it transfers no ownership by itself.
pub(super) fn expiry_snapshot(function: &super::schema::Function) -> Option<&super::schema::Type> {
    use super::schema::Type;
    if detached_result(function) && expiry_backing(function).is_none() {
        return None;
    }
    match &function.parameters.first()?.value_type {
        Type::Reference {
            mutable: true,
            pointee,
        } => Some(pointee),
        _ => None,
    }
}

/// Whether `generic`, a function's importer name, is a Click library
/// generic function: no import has it, only the instances its calls name,
/// so its block is dropped once they are written out.
pub fn is_library_generic(generic: &str) -> bool {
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
/// and the library line of each concrete method an import calls.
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
        // Concrete contracts are indexed by the same path the importer resolved.
        let method = concrete::lookup(&function.name)
            .unwrap_or_else(|| panic!("core method `{specification}` has no library contract"));
        source.push('\n');
        source.push_str(method.contract);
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

    /// Each integer specification has exactly one concrete contract.
    #[test]
    fn every_integer_method_has_one_library_line() {
        let mut expected = BTreeSet::new();
        for (ty, _, source) in MODULES {
            for method in functions(source) {
                let name = super::super::names::qualified_name([*ty, method]);
                let line = concrete::lookup(&name)
                    .unwrap_or_else(|| panic!("{ty}::{method}"))
                    .contract;
                assert!(line.ends_with(" }"), "{line}");
                assert!(
                    line.contains(&format!("ensures result == click::rust::{ty}::{method}(")),
                    "{line}"
                );
                expected.insert(line);
            }
        }
        // Byte classification uses the shared bytes predicate, not a
        // specification exported by every integer type.
        for method in ["is_ascii_whitespace", "is_ascii_digit"] {
            let name = super::super::names::qualified_name(["u8", method]);
            expected.insert(concrete::lookup(&name).unwrap().contract);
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
            value_layouts: vec![],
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
                copy_parameters: Default::default(),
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
