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
mod effects;
mod openings;
use super::names;
use super::schema::RustExport;
pub use effects::IndexedOwner;
use effects::{Backing, CATALOG};
pub(super) use openings::link_openings;
pub use openings::{LoanProtocol, loan_protocols};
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

/// Resolve the nominal owner before reading its projections. Neither
/// its representation nor an equal sequence can select another owner.
pub fn indexed_owner(name: &str) -> Option<IndexedOwner> {
    crate::instrumentation::record_deterministic_work(1);
    CATALOG.owners.get(name).copied()
}

/// Only the bundled interface can connect a compiler-selected operation
/// to a predicate member. The member signature is checked by Click.
pub fn precondition_predicate(operation: &str) -> Option<(&'static str, &'static str)> {
    crate::instrumentation::record_deterministic_work(1);
    CATALOG.preconditions.get(operation).copied()
}

pub fn cleanup_owner(generic: &str) -> Option<IndexedOwner> {
    CATALOG.drops.get(generic).copied()
}

pub(super) fn formal_parameters(generic: &str) -> Option<&'static [String]> {
    Some(&CATALOG.declaration(generic)?.parameters)
}

/// Rust calls these methods on a slice after a receiver conversion. Only
/// an interface for that conversion returning an optional element applies.
pub(super) fn optional_element_parameters(path: &str, mutable: bool) -> Option<&'static [String]> {
    CATALOG.receivers.get(path)?;
    let method = CATALOG.declaration(&names::qualified_name(path.split("::")))?;
    (mutable_receiver(path) == mutable && method.optional_element(mutable))
        .then_some(&method.parameters)
}

pub(super) fn layout_words(name: &str) -> Option<u32> {
    CATALOG.layouts.get(name).copied()
}

pub(super) fn handle(name: &str) -> Option<effects::Handle> {
    CATALOG.handles.get(name).copied()
}

pub fn handle_owner(name: &str) -> Option<IndexedOwner> {
    indexed_owner(handle(name)?.owner)
}

pub fn is_range_handle(name: &str) -> bool {
    handle(name).is_some_and(|h| h.range)
}

pub(super) fn receiver_conversion(method: &str) -> Option<&'static str> {
    CATALOG.receivers.get(method).copied()
}

pub(super) fn is_conversion(method: &str) -> bool {
    CATALOG.conversions.contains(method)
}

pub(super) fn mutable_receiver(method: &str) -> bool {
    CATALOG
        .loans
        .get(method)
        .is_some_and(|loan| loan.backing == Backing::Mutable)
}

pub(super) fn is_split(method: &str) -> bool {
    CATALOG.splits.contains_key(method)
}

pub(super) fn nested_split(parent: &super::schema::Function) -> Option<&'static str> {
    CATALOG.splits.get(resolved_operation(parent)?).copied()
}

pub(super) fn is_nested_split(f: &super::schema::Function) -> bool {
    resolved_operation(f).is_some_and(|method| CATALOG.nested.contains(method))
}

/// Check the importer's path against the selected instance. The caller
/// looks up the effect itself. All effect keys already name declarations,
/// so walking a chain of handles needs no second signature lookup per edge.
fn resolved_operation(f: &super::schema::Function) -> Option<&str> {
    let method = f.core_method.as_deref()?;
    let (generic, arguments) = names::split_type_arguments(&f.name);
    (!arguments.is_empty() && generic == names::qualified_name(method.split("::")))
        .then_some(method)
}

/// The `core_method` of `Box::new`, which moves a value into a new box.
pub(super) const BOX_NEW: &str = "Box::new";

/// The `core_method` of a box's free, `<Box<T> as Drop>::drop`.
pub(super) const BOX_DROP: &str = "Box::drop";

/// The `core_method` of `core::mem::drop`, the abstract drop of a value.
pub(super) const MEM_DROP: &str = "mem::drop";

/// The importer name of a library owner operation at one type argument.
pub(super) fn owner_function(method: &str, argument: &str) -> String {
    let (ty, name) = method.split_once("::").expect("a qualified owner method");
    let mut function = super::names::qualified_name([ty, name]);
    super::names::push_type_argument(&mut function, argument);
    function
}

pub(super) fn owner_signature(
    method: &str,
    argument: &super::schema::Type,
) -> (&'static str, super::schema::Type, super::schema::Type) {
    CATALOG
        .declaration(&names::qualified_name(method.split("::")))
        .and_then(|declaration| declaration.owner_signature(argument))
        .expect("declared owner operation")
}

/// The Click library file that states the integer core methods, one
/// single-line `fn` per method and type, `u32::min`.
const INTEGER_LIBRARY: &str = include_str!("../../../library/rust/integers.interface.click");

const STR_LIBRARY: &str = include_str!("../../../library/rust/str.interface.click");

/// The importer identifies the external item. The catalog supplies
/// exactly its library contract, including for synthetic companions.
fn library_function(function: &super::schema::Function) -> Option<(String, &'static str)> {
    function.core_method.as_ref()?;
    let (generic, arguments) = names::split_type_arguments(&function.name);
    if arguments.is_empty() {
        return None;
    }
    let file = CATALOG.declaration(&generic)?.file;
    Some((generic, file))
}

/// The library generic function a core method is an instance of, by
/// importer name ([`library_function`]).
pub(super) fn library_generic(function: &super::schema::Function) -> Option<String> {
    library_function(function).map(|(generic, _)| generic)
}

/// A read-only interface whose result is a total usize projection of
/// the entry value. A shared signature alone does not establish this.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct LoanObserver {
    method: &'static str,
}

impl LoanObserver {
    pub fn named(name: &str) -> Option<Self> {
        CATALOG.observers.get(name).copied()
    }

    pub fn all() -> impl Iterator<Item = Self> {
        CATALOG.observers.values().copied()
    }

    pub fn generic(self) -> String {
        super::names::qualified_name(self.method.split("::"))
    }

    /// The same contract supplies the observer and its pure model.
    pub fn library(self) -> &'static str {
        CATALOG
            .declaration(&self.generic())
            .expect("registered observer")
            .file
    }

    pub(super) fn resolve(function: &super::schema::Function) -> Option<Self> {
        use super::schema::Type;
        let [parameter] = function.parameters.as_slice() else {
            return None;
        };
        let method = function.core_method.as_deref()?;
        let observer = Self::named(method)?;
        (matches!(parameter.value_type, Type::Reference { mutable: false, .. })
            && function.return_type == Type::Usize
            && function.name == observer.instance(&parameter.value_type)?)
        .then_some(observer)
    }

    pub(super) fn instance(self, receiver: &super::schema::Type) -> Option<String> {
        use super::schema::Type;
        let Type::Reference { pointee, .. } = receiver else {
            return None;
        };
        let Type::Collection {
            constructor,
            element,
        } = pointee.as_ref()
        else {
            return None;
        };
        if self.method.split_once("::")?.0 != constructor {
            return None;
        }
        let mut name = self.generic();
        super::names::push_type_argument(&mut name, &element.resource_type_name()?);
        Some(name)
    }

    pub(super) fn declaration(
        self,
        name: &str,
        receiver: &super::schema::Place,
    ) -> super::schema::Function {
        use super::schema::Type;
        let mut shared = receiver.value_type.clone();
        if let Type::Reference { mutable, .. } = &mut shared {
            *mutable = false;
        }
        super::charon::generic_declaration(
            name,
            Type::Usize,
            [shared],
            self.method.into(),
            receiver.span.clone(),
        )
    }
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

pub(super) fn loan_expiry(path: &str, name: String) -> Option<super::LoanExpiry> {
    let effect = CATALOG.loans.get(path)?;
    Some(super::LoanExpiry {
        name,
        with_result: effect.with_result,
        arguments: effect.saved,
    })
}

/// Resolve the ABI at the library boundary. Both the declaration and
/// all calls, including forwarded calls, use this description.
pub(super) fn returned_loan(function: &super::schema::Function) -> Option<super::ReturnedLoan> {
    use super::{LoanBacking, LoanInput, ReturnedLoan, schema::Type};
    let path = resolved_operation(function)?;
    let effects = CATALOG.loans.get(path)?;
    let companion = on_expiry(function)?;
    let receiver = &function.parameters.first()?.value_type;
    let backing = match effects.backing {
        Backing::Shared => LoanBacking::Shared,
        Backing::Mutable => LoanBacking::Mutable,
        Backing::Detached => LoanBacking::Detached,
        Backing::DetachedMut => {
            let Type::Reference {
                mutable: true,
                pointee,
            } = receiver
            else {
                return None;
            };
            let Type::Borrowed {
                constructor,
                element,
            } = pointee.as_ref()
            else {
                return None;
            };
            let handle = handle(constructor)?;
            if !handle.mutable {
                return None;
            }
            LoanBacking::DetachedMut(Type::Reference {
                mutable: true,
                pointee: Box::new(Type::Collection {
                    constructor: handle.owner.into(),
                    element: element.clone(),
                }),
            })
        }
        Backing::Inherited => {
            LoanBacking::Inherited(function.parameters.last()?.value_type.clone())
        }
    };
    let explicit =
        function.parameters.len() - usize::from(matches!(backing, LoanBacking::Inherited(_)));
    Some(ReturnedLoan {
        projection: Default::default(),
        operation: function.name.clone(),
        receiver: 0,
        arguments: (1..explicit).map(LoanInput::Parameter).collect(),
        backing,
        expiry: loan_expiry(path, companion)?,
        transparent: true,
    })
}

/// These resolved library operations change the handle while preserving
/// the single loan of their receiver.
pub(super) fn forwards_range(function: &super::schema::Function) -> bool {
    resolved_operation(function).is_some_and(|method| CATALOG.forwards.contains(method))
}

/// Whether `generic`, a function's importer name, is a Click library
/// generic function: no import has it, only the instances its calls name,
/// so its block is dropped once they are written out.
pub fn is_library_generic(generic: &str) -> bool {
    CATALOG.declaration(generic).is_some()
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
            enum_templates: Default::default(),
            contract_methods: Default::default(),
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
