//! The type resources a Rust sidecar names, written into its tokens after
//! its derived authority.
//!
//! A type resource is the resource a value of a type holds, found from the
//! type alone, the same way at every type:
//!
//! - a type the library declares, such as `type Box<T> { owns allocation(self,
//!   sizeof(T)); owns *self; owns T(*self); }`, holds that declaration's
//!   clauses at its arguments, whatever they are: `Box<u32>`,
//!   `Box<Box<u32>>` or `Box<Wrap<T>>`;
//! - a type parameter not bound by `Copy` holds its abstract resource,
//!   `T(v)`. A scalar or a `Copy` parameter owns nothing;
//! - a struct without a separate drop invariant holds what its fields'
//!   values hold, `Wrap<T>(w)` being `T(w.value)`, `Wrap<Box<u32>>(w)`
//!   being `Box<u32>(w.value)` and `m::Log(l)` being `Vec<u8>(l.bytes)`;
//! - an enum holds what the fields of its active variant own. The
//!   imported declaration retains each field's source type even when
//!   several distinct types have the same representation.
//!
//! A sidecar names a type resource as that type applied to a value,
//! `unfold(Option<Box<box_fields::Cell>>(self.slot))`, and each declared
//! instance it names is defined once from the library's clauses. Holding a
//! struct field that holds a box, `owns self.slot;`, holds the box's
//! resource too, with the clause's own access.
//!
//! Every other token is kept, with its position.

use super::rust_trait_objects::{Spanned, is_ident, matching};
use super::*;
use crate::languages::interface::RecordLayout;

use crate::languages::rust::EnumInstances;
use crate::languages::rust::names::type_parts;

/// Importer keys for the free parameters of selected instances and
/// the binders declared in this unit. Only the compiler establishes Copy.
#[derive(Clone, Default)]
pub(super) struct TypeParameters {
    pub declared: BTreeSet<String>,
    pub copy: BTreeSet<String>,
}

/// Visit the head's own binders, skipping nested trait arguments.
fn parameters_at(
    source: &[Spanned],
    index: usize,
    mut visit: impl FnMut(&str, bool),
) -> Option<(usize, usize)> {
    let token = |at: usize| source.get(at).map(|(token, _)| token);
    let resource = is_ident(source.get(index), "resource");
    let open = if resource || is_ident(source.get(index), "fn") {
        // `fn path::name<...>(`: the list after the path.
        let mut at = index + 1;
        while matches!(token(at), Some(Token::Ident(_) | Token::ColonColon)) {
            at += 1;
        }
        at
    } else if is_ident(source.get(index), "impl") {
        index + 1
    } else {
        return None;
    };
    if token(open) != Some(&Token::LessThan) {
        return None;
    }
    let close = matching(source, open)?;
    let mut at = open + 1;
    while at < close {
        let Some((Token::Ident(name), _)) = source.get(at) else {
            at += 1;
            continue;
        };
        let mut bounded_copy = false;
        let mut bounded_callable = false;
        at += 1;
        if token(at) == Some(&Token::Colon) {
            at += 1;
            let mut depth = 0usize;
            while at < close && (depth > 0 || token(at) != Some(&Token::Comma)) {
                match token(at) {
                    Some(Token::LParen | Token::LessThan | Token::LBracket | Token::LBrace) => {
                        depth += 1;
                    }
                    Some(Token::RParen | Token::GreaterThan | Token::RBracket | Token::RBrace) => {
                        depth = depth.saturating_sub(1);
                    }
                    _ if depth == 0 => {
                        bounded_copy |= is_ident(source.get(at), "Copy");
                        bounded_callable |= is_ident(source.get(at), "Fn")
                            || is_ident(source.get(at), "FnMut")
                            || is_ident(source.get(at), "FnOnce");
                    }
                    _ => {}
                }
                at += 1;
            }
        }

        if !bounded_callable {
            visit(name, bounded_copy);
        }
        if token(at) == Some(&Token::Comma) {
            at += 1;
        }
    }
    Some((open, close))
}

type CopyBounds<'a> = (&'a str, &'a BTreeSet<String>);
type MethodBounds<'a> =
    BTreeMap<crate::languages::rust::names::MethodOwner, BTreeMap<&'a str, CopyBounds<'a>>>;

pub(super) fn missing_copy_bound(function: &str, parameter: &str) -> String {
    format!(
        "`{parameter}: Copy` is not a bound of `{}` in the Rust source; write the type \
         parameter with the bounds the source gives it",
        crate::languages::rust::names::display_rust_names(function)
    )
}

/// Attach the compiler's method declarations to their source binders.
/// A method declares both the impl's slots and its own slots. The two
/// heads select their own names from that declaration.
fn bind_impl<'a>(
    source: &[Spanned],
    start: usize,
    methods: &MethodBounds<'a>,
    bindings: &mut BTreeMap<usize, CopyBounds<'a>>,
) -> Option<()> {
    use crate::languages::rust::names::MethodOwner;
    let mut at = start + 1;
    if matches!(source.get(at)?.0, Token::LessThan) {
        at = matching(source, at)? + 1;
    }
    let first = type_at(source, &mut at, &mut 0)?;
    let (receiver, implemented) = if is_ident(source.get(at), "for") {
        at += 1;
        (type_at(source, &mut at, &mut 0)?, Some(first))
    } else {
        (first, None)
    };
    let methods = methods.get(&MethodOwner {
        receiver,
        implemented,
    })?;
    if source.get(at)?.0 != Token::LBrace {
        return None;
    }
    let close = matching(source, at)?;
    for index in at + 1..close {
        crate::instrumentation::record_deterministic_work(1);
        if is_ident(source.get(index), "fn")
            && let Token::Ident(name) = &source[index + 1].0
            && let Some(&bounds) = methods.get(name.as_str())
        {
            bindings.entry(start).or_insert(bounds);
            bindings.insert(index, bounds);
        }
    }
    Some(())
}

/// Use the importer's keys before specializing any contract. The impl's
/// binder includes all its methods and each function's attached proof.
/// An occurrence at a call site belongs to the caller's scope.
pub(super) fn scope_copy_parameters(
    tokens: Vec<Token>,
    positions: Vec<SourcePosition>,
    bounds: &BTreeMap<String, BTreeSet<String>>,
) -> Result<(Vec<Token>, Vec<SourcePosition>), ClickError> {
    use crate::languages::rust::names::{
        declared_method, parameter_needs_escape, scoped_parameter, scoped_parameter_source,
    };
    let mut keys = BTreeMap::new();
    let mut methods = MethodBounds::new();
    for (name, copy) in bounds {
        for key in copy {
            if let Some(name) = scoped_parameter_source(key) {
                keys.insert(name, key);
            }
        }
        if let Some((owner, method)) = declared_method(name) {
            methods
                .entry(owner)
                .or_default()
                .insert(method, (name, copy));
        }
    }
    if keys.is_empty()
        && !tokens.iter().any(
            |t| matches!(t, Token::Ident(name) if name == "Copy" || parameter_needs_escape(name)),
        )
    {
        return Ok((tokens, positions));
    }
    let mut source: Vec<Spanned> = tokens.into_iter().zip(positions).collect();
    let mut bindings = BTreeMap::new();
    for index in 0..source.len() {
        crate::instrumentation::record_deterministic_work(1);
        // Generated extern instances already have the importer's keys.
        let external = index > 0 && is_ident(source.get(index - 1), "extern");
        // A contract can omit a bound that Rust establishes. Use the
        // exact function's declaration even if another function spells
        // its parameter the same way. An impl binds its own parameters.
        if !methods.is_empty() && is_ident(source.get(index), "impl") {
            bind_impl(&source, index, &methods, &mut bindings);
        }
        let function = if let Some(&bound) = bindings.get(&index) {
            Some(bound)
        } else if is_ident(source.get(index), "fn") {
            super::rust_generic_functions::function_path(&source, index)
                .and_then(|(name, _)| bounds.get_key_value(&name))
                .map(|(name, copy)| (name.as_str(), copy))
        } else {
            None
        };
        let mut scope = BTreeMap::new();
        let mut invalid = None;
        let Some((open, close)) = parameters_at(&source, index, |name, copy| {
            let key = keys
                .get(name)
                .copied()
                .filter(|key| function.map_or(copy, |(_, bound)| bound.contains(*key)));
            if let Some(key) = key {
                scope.insert(name.to_owned(), key.clone());
            } else if copy && let Some((function, _)) = function {
                // Resource elaboration uses the source's ownership. A
                // false bound must fail before that yields a secondary
                // diagnostic about a missing transfer in the contract.
                invalid.get_or_insert_with(|| missing_copy_bound(function, name));
            } else if !external && parameter_needs_escape(name) {
                scope.insert(name.to_owned(), scoped_parameter(name, copy));
            }
        }) else {
            continue;
        };
        if let Some(message) = invalid {
            return Err(super::rust_trait_objects::error_at(
                &source[open].1,
                message,
            ));
        }
        if scope.is_empty() {
            continue;
        }
        let Some(body) = (close + 1..source.len())
            .find(|&i| matches!(source[i].0, Token::LBrace | Token::Semicolon))
        else {
            continue;
        };
        let Some(mut end) = matching(&source, body) else {
            continue;
        };
        if is_ident(source.get(end + 1), "by")
            && let Some(proof) = matching(&source, end + 2)
        {
            end = proof;
        }
        let positions = super::contract_bindings::rust_type_positions(&source[close + 1..=end]);
        for at in open + 1..=end {
            crate::instrumentation::record_deterministic_work(1);
            if at > close && !positions[at - close - 1] {
                continue;
            }
            if let Token::Ident(word) = &mut source[at].0
                && let Some(key) = scope.get(word.as_str())
            {
                word.clone_from(key);
            }
        }
    }
    Ok(source.into_iter().unzip())
}

/// Free bindings of a compiler-selected instance. The importer gives
/// each argument its qualified type identity, including the caller's
/// scoped key for a parameter with a Copy bound. Neither constructors
/// nor nominal leaves introduce binders.
pub(super) fn bind_instance_arguments<E>(
    parameters: &mut BTreeSet<String>,
    arguments: &[String],
    structs: &BTreeMap<String, RecordLayout>,
    enums: &BTreeMap<String, E>,
) {
    let mut pending = arguments.iter().map(String::as_str).collect::<Vec<_>>();
    while let Some(argument) = pending.pop() {
        crate::instrumentation::record_deterministic_work(1);
        let (_, nested) = type_parts::<&str>(argument);
        if !nested.is_empty() {
            pending.extend(nested);
        } else if parameter_leaf(argument, structs, enums) {
            parameters.insert(argument.to_string());
        }
    }
}

/// An unqualified leaf in a program type is a parameter unless the
/// compiler knows a nominal type with that spelling or it is a primitive.
pub(super) fn parameter_leaf<E>(
    name: &str,
    structs: &BTreeMap<String, RecordLayout>,
    enums: &BTreeMap<String, E>,
) -> bool {
    name != "str"
        && super::rust_syntax::rust_scalar_type(name).is_none()
        && !crate::languages::rust::names::is_rust_name(name)
        && !structs.contains_key(name)
        && !enums.contains_key(name)
}

/// Add local binders to the parameters that came with the arguments.
/// A separately parsed interface has no declaration for its caller.
fn declare_parameters(
    source: &[Spanned],
    structs: &BTreeMap<String, RecordLayout>,
    enums: &EnumInstances,
    declared: &mut BTreeSet<String>,
) {
    for index in 0..source.len() {
        let external = index > 0 && is_ident(source.get(index - 1), "extern");
        parameters_at(source, index, |name, _| {
            // Only after source binders have been escaped can a written
            // instance name a concrete argument such as Box_A3_u32.
            if concrete_type_name(name)
                || (external && (structs.contains_key(name) || enums.contains_key(name)))
            {
                return;
            }
            declared.insert(name.to_owned());
        });
    }
}

/// Whether `name` names a type, not a type parameter: a Rust scalar, a
/// crate path, or an instance written with its type arguments, the box's
/// `Box_A3_u32`.
fn concrete_type_name(name: &str) -> bool {
    super::rust_syntax::rust_scalar_type(name).is_some()
        || crate::languages::rust::names::is_rust_name(name)
        || !type_parts::<&str>(name).1.is_empty()
}

/// A type's importer name as its base and its type arguments: `Box_A3_u32`
/// is `Box` at `[u32]`, a crate struct's instance
/// `__rust_q_I14_owned_generics_I4_Wrap_A1_T` its path at `[T]`. A name
/// without arguments is itself, with none.
pub(super) fn split_type(name: &str) -> (String, Vec<String>) {
    type_parts(name)
}

/// The type spelled at `*at`, `T`, `u32`, `m::Cell`, `Box<u32>` or
/// `m::Wrap<Box<T>>`, as the importer names it, `m::Wrap<Box<T>>` as its
/// path with each argument's name appended (`push_type_argument`). A `>>`
/// closes two argument lists: `pending` counts those it closed beyond the
/// innermost one.
pub(super) fn type_at(source: &[Spanned], at: &mut usize, pending: &mut usize) -> Option<String> {
    let token = |at: usize| source.get(at).map(|(token, _)| token);
    let start = *at;
    if !matches!(token(*at), Some(Token::Ident(_))) {
        return None;
    }
    *at += 1;
    while token(*at) == Some(&Token::ColonColon) && matches!(token(*at + 1), Some(Token::Ident(_)))
    {
        *at += 2;
    }
    let segments = source[start..*at]
        .iter()
        .step_by(2)
        .map(|(token, _)| match token {
            Token::Ident(word) => word.as_str(),
            _ => unreachable!("a type path segment is an identifier"),
        })
        .collect::<Vec<_>>();
    let name = crate::languages::rust::names::library_type(&segments)
        .map(str::to_owned)
        .unwrap_or_else(|| crate::languages::rust::names::path_name(&segments));
    if token(*at) == Some(&Token::LessThan) {
        *at += 1;
        let mut arguments = Vec::new();
        loop {
            crate::instrumentation::record_deterministic_work(1);
            arguments.push(type_at(source, at, pending)?);
            // An inner `>>` closed this list too.
            if *pending > 0 {
                *pending -= 1;
                break;
            }
            match token(*at)? {
                Token::Comma => *at += 1,
                Token::GreaterThan => {
                    *at += 1;
                    break;
                }
                Token::ShiftRight => {
                    *at += 1;
                    *pending += 1;
                    break;
                }
                _ => return None,
            }
        }
        // Use the signature's instance name at every depth, including the
        // outermost owner. Vec<u64> and Vec<usize> are one instance on
        // this target whether written directly or nested inside a loan.
        return Some(super::rust_syntax::rust_type_instance_name(
            &[name],
            &arguments,
        ));
    }
    Some(name)
}

/// Canonicalize the short spelling of a library type just as a type in
/// the signature is canonicalized. Crate paths are already encoded.
fn instance_name(name: &str, base: String, arguments: &[String]) -> String {
    if name.starts_with("__rust_q") {
        name.to_string()
    } else {
        super::rust_syntax::rust_type_instance_name(&[base], arguments)
    }
}

/// A complete type in a signature, for looking up its imported declaration.
pub(super) fn signature_type(source: &[Spanned]) -> Option<String> {
    let mut at = 0;
    let mut pending = 0;
    let name = type_at(source, &mut at, &mut pending)?;
    if at != source.len() || pending != 0 {
        return None;
    }
    Some(name)
}

/// The receiver of an inherent or destructor implementation. Its type
/// can be abstract (`impl<T> m::Cell<T>`) or already specialized.
/// Trait objects have their own authority and dispatch rules.
pub(super) struct ImplReceiver {
    pub path: std::ops::Range<usize>,
    pub name: String,
    pub destructor: Option<crate::languages::rust::names::RustDestructor>,
}

impl ImplReceiver {
    /// From an owned receiver to the start of its contract. A generic
    /// instance has the same signature, with an `extern` before the method.
    pub(super) fn consuming_receiver(&self, source: &[Spanned]) -> Option<std::ops::Range<usize>> {
        use crate::languages::rust::names::RustDestructor;
        let target @ RustDestructor::Glue(_) = self.destructor.as_ref()? else {
            return None;
        };
        let start = self.path.end + 1;
        let method = start + usize::from(is_ident(source.get(start), "extern"));
        matches!(source.get(method..)?,
            [(Token::Ident(f), _), (Token::Ident(name), _), (Token::LParen, _),
            (Token::Ident(receiver), _), (Token::RParen, _), (Token::LBrace, _), ..]
            if f == "fn" && name == target.method() && receiver == "self")
        .then_some(method + 3..method + 6)
    }
}

pub(super) fn impl_receiver(source: &[Spanned], index: usize) -> Option<ImplReceiver> {
    use crate::languages::rust::names::RustDestructor;
    if !is_ident(source.get(index), "impl") {
        return None;
    }
    let mut head = index + 1;
    if matches!(source.get(head), Some((Token::LessThan, _))) {
        head = matching(source, head)? + 1;
    }
    let destructor = is_ident(source.get(head + 1), "for");
    let start = if destructor { head + 2 } else { head };
    let mut end = start;
    let mut pending = 0;
    let name = type_at(source, &mut end, &mut pending)?;
    if pending != 0 || !matches!(source.get(end), Some((Token::LBrace, _))) {
        return None;
    }
    let destructor = if !destructor {
        None
    } else if is_ident(source.get(head), "Destruct") {
        Some(RustDestructor::Glue(name.clone()))
    } else if is_ident(source.get(head), "Drop") {
        Some(RustDestructor::Drop(name.clone()))
    } else {
        return None;
    };
    Some(ImplReceiver {
        path: start..end,
        name,
        destructor,
    })
}

/// The same constructor pattern selects both the resource owned by an
/// enum and the preconditions to destroy its active fields.
pub(super) fn variant_pattern(
    declaration: &crate::languages::rust::schema::Enum,
    variant: &crate::languages::rust::schema::Variant,
    bindings: &[String],
) -> Vec<Token> {
    let datatype = declaration.generic.as_ref().unwrap_or(&declaration.name);
    let mut tokens = vec![
        Token::Ident(datatype.clone()),
        Token::ColonColon,
        Token::Ident(variant.name.clone()),
    ];
    if !bindings.is_empty() {
        tokens.push(Token::LParen);
        for (index, binding) in bindings.iter().enumerate() {
            if index != 0 {
                tokens.push(Token::Comma);
            }
            tokens.push(Token::Ident(binding.clone()));
        }
        tokens.push(Token::RParen);
    }
    tokens
}

/// What a value of a type owns (`design/abstract-types.md`, section 3).
#[derive(Clone, Debug, Eq, PartialEq)]
enum Owned {
    /// No implicit transfer, as for a scalar or a `Copy` parameter.
    Nothing,
    /// A type parameter's abstract type resource, `T(v)`.
    Abstract(String),
    /// A type the library declares a type resource for, `type Box<T>`: that
    /// resource at the type's arguments, named as the type is.
    Declared(String),
    /// An enum's resource name and the importer name of its declaration.
    Enum { name: String, instance: String },
    /// A crate struct: what each field's value owns, `Wrap<T>(w)` being
    /// `T(w.value)`.
    Fields(std::rc::Rc<[(String, Owned)]>),
}

/// A moved value keeps its owner folded, unless a concrete signature
/// can expose the cells of a selected library declaration.
pub(super) enum Transfer {
    Folded,
    Declared(String),
}

/// The nominal declaration used for both a move and the consuming
/// operation. A type can have a nontrivial destructor even when all
/// of its fields own nothing, so keep the declaration until selection.
pub(super) enum ValueShape<'a> {
    Trivial,
    Parameter,
    Declared(String),
    Record(&'a RecordLayout),
    Enum {
        instance: String,
        declaration: &'a crate::languages::rust::schema::Enum,
        arguments: Vec<String>,
    },
}

/// The types a sidecar names, and what their values own.
pub(super) struct Ownership<'a> {
    struct_layouts: &'a BTreeMap<String, RecordLayout>,
    enums: &'a EnumInstances,
    /// Inspect each instance's fields once even when many clauses use it.
    cache: std::cell::RefCell<BTreeMap<String, Option<Owned>>>,
    parameters: TypeParameters,
    /// The resources the sidecar declares, which a type's name never
    /// shadows.
    declared: BTreeSet<String>,
    /// A consuming contract takes the ordinary field resources, even
    /// when the implementation runs compiler glue at the record's place.
    consuming: BTreeSet<String>,
}

impl<'decl> Ownership<'decl> {
    pub(super) fn new(
        source: &[Spanned],
        struct_layouts: &'decl BTreeMap<String, RecordLayout>,
        enums: &'decl EnumInstances,
        mut parameters: TypeParameters,
    ) -> Self {
        declare_parameters(source, struct_layouts, enums, &mut parameters.declared);
        let mut declared = BTreeSet::new();
        let mut consuming = BTreeSet::new();
        for (at, pair) in source.windows(2).enumerate() {
            if let [(Token::Ident(keyword), _), (Token::Ident(name), _)] = pair
                && keyword == "resource"
            {
                declared.insert(name.clone());
            }
            if let Some(implementation) = impl_receiver(source, at)
                && struct_layouts.contains_key(&implementation.name)
                && implementation.consuming_receiver(source).is_some()
            {
                consuming.insert(implementation.name);
            }
        }
        Self {
            struct_layouts,
            enums,
            cache: Default::default(),
            parameters,
            declared,
            consuming,
        }
    }

    /// Implicit moves use exactly the lookup of an explicit T(x).
    /// Types without a value rule (e.g. a reference) confer no *move*.
    pub(super) fn transfer(&self, name: &str) -> Option<Transfer> {
        match self.owned(name)? {
            Owned::Nothing => None,
            Owned::Declared(resource) => Some(Transfer::Declared(resource)),
            _ => Some(Transfer::Folded),
        }
    }

    /// A consuming record must have an unambiguous structural owner.
    /// In particular a sidecar resource sharing its name cannot stand in
    /// for the field permissions supplied by a move.
    pub(super) fn transfers_fields(&self, name: &str) -> bool {
        matches!(self.owned(name), Some(Owned::Nothing | Owned::Fields(_)))
    }

    /// In a variant a record is a single-constructor product, not the
    /// address of a local object. Project its fields in declaration order
    /// both when determining ownership and when writing the owner.
    fn payload_fields<'a>(
        &'a self,
        field: &'a crate::languages::rust::schema::Type,
    ) -> impl Iterator<Item = (Option<usize>, &'a crate::languages::rust::schema::Type)> {
        let product = match field {
            crate::languages::rust::schema::Type::Record { name } => self.enums.get(name),
            _ => None,
        };
        let fields = match product {
            Some(instance) => instance.declaration.variants[0].fields.as_slice(),
            None => std::slice::from_ref(field),
        };
        fields
            .iter()
            .enumerate()
            .map(move |(index, field)| (product.map(|_| index), field))
    }

    /// What a value of the type named `name` owns; `None` for a name that
    /// is not a type.
    fn owned(&self, name: &str) -> Option<Owned> {
        crate::instrumentation::record_deterministic_work(1);
        if let Some(known) = self.cache.borrow().get(name) {
            return known.clone();
        }
        let owned = self.resolve(name);
        self.cache
            .borrow_mut()
            .insert(name.to_owned(), owned.clone());
        owned
    }

    pub(super) fn product_type(&self, name: &str) -> Option<crate::kernel::TypeParameterName> {
        self.struct_layouts.get(name)?;
        Some(self.enums.get(name)?.value_type)
    }

    /// Inside a value an embedded record is represented by its
    /// single constructor. A standalone record uses the object layout.
    pub(super) fn shape(&self, name: &str, embedded: bool) -> Option<ValueShape<'decl>> {
        if super::rust_syntax::rust_scalar_type(name).is_some()
            || self.parameters.copy.contains(name)
        {
            return Some(ValueShape::Trivial);
        }
        if self.parameters.declared.contains(name) {
            return Some(ValueShape::Parameter);
        }
        let (base, arguments) = split_type(name);
        if !arguments.is_empty() {
            // A nested argument carries its full importer path, even
            // when the enclosing type was written with a short name.
            let declared = crate::languages::rust::names::library_type_base(&base).unwrap_or(&base);
            if super::rust_reference_authority::declares_type_resource(declared) {
                let mut resource = declared.to_string();
                for argument in &arguments {
                    crate::languages::rust::names::push_type_argument(&mut resource, argument);
                }
                return Some(ValueShape::Declared(resource));
            }
        }
        // Resolve this instance's fields directly. A crate may only
        // import Wrap<Box<u32>>, with no abstract Wrap<T> declaration
        // in the sidecar. The compiler substitutes the fields in both.
        if !embedded && let Some(layout) = self.struct_layouts.get(name) {
            return Some(ValueShape::Record(layout));
        }
        let instance = instance_name(name, base, &arguments);
        let declaration = &self.enums.get(&instance)?.declaration;
        Some(ValueShape::Enum {
            instance,
            declaration,
            arguments,
        })
    }

    fn resolve(&self, name: &str) -> Option<Owned> {
        if self.declared.contains(name) {
            return None;
        }
        match self.shape(name, false)? {
            ValueShape::Trivial => Some(Owned::Nothing),
            ValueShape::Parameter => Some(Owned::Abstract(name.to_string())),
            ValueShape::Declared(resource) => Some(Owned::Declared(resource)),
            ValueShape::Record(layout) => {
                if !self.implicit_field(name) {
                    // The explicit destructor contract carries the recursive
                    // invariant instead of expanding it one link at a time.
                    return Some(Owned::Nothing);
                }
                let mut fields = Vec::new();
                for (field, layout) in layout.fields_in_order() {
                    let Some(ty) = layout.rust_type() else {
                        continue;
                    };
                    let owned = self.owned(ty)?;
                    if owned != Owned::Nothing {
                        fields.push((field.to_string(), owned));
                    }
                }
                Some(if fields.is_empty() {
                    Owned::Nothing
                } else {
                    Owned::Fields(fields.into())
                })
            }
            ValueShape::Enum {
                instance,
                declaration,
                arguments,
            } => {
                let mut holds = false;
                for (_, field) in declaration
                    .variants
                    .iter()
                    .flat_map(|v| &v.fields)
                    .flat_map(|field| self.payload_fields(field))
                {
                    if let Some(ty) = field.resource_type_name() {
                        holds |= self.owned(&ty)? != Owned::Nothing;
                    }
                }
                if !holds {
                    return Some(Owned::Nothing);
                }
                let mut resource = declaration
                    .generic
                    .clone()
                    .unwrap_or_else(|| instance.clone());
                if declaration.generic.is_some() {
                    for argument in &arguments {
                        crate::languages::rust::names::push_type_argument(&mut resource, argument);
                    }
                }
                Some(Owned::Enum {
                    name: resource,
                    instance,
                })
            }
        }
    }

    /// The fields of the struct `name` that own something, with their types,
    /// also where a destructor contract carries them; `None` for another type.
    pub(super) fn owning_fields(&self, name: &str) -> Option<Vec<(String, String)>> {
        let ValueShape::Record(layout) = self.shape(name, false)? else {
            return None;
        };
        Some(
            layout
                .fields_in_order()
                .into_iter()
                .filter_map(|(field, layout)| Some((field, layout.rust_type()?)))
                .filter(|(_, ty)| !matches!(self.owned(ty), None | Some(Owned::Nothing)))
                .map(|(field, ty)| (field.to_owned(), ty.to_owned()))
                .collect(),
        )
    }

    /// An explicitly modeled recursive record keeps its own invariant.
    /// Its owning fields are described by that invariant, not added a
    /// second time by the implicit field rule.
    fn implicit_field(&self, name: &str) -> bool {
        if let Some(layout) = self.struct_layouts.get(name) {
            return !layout.has_rust_drop_glue() || self.consuming.contains(name);
        }
        type_parts::<&str>(name)
            .1
            .into_iter()
            .all(|ty| self.implicit_field(ty))
    }

    /// The type parameters `name` is written at, `T` of `Box<Wrap<T>>`, in
    /// order.
    fn parameters_of(&self, name: &str, found: &mut Vec<String>) {
        if self.parameters.declared.contains(name) {
            if !found.iter().any(|known| known == name) {
                found.push(name.to_string());
            }
            return;
        }
        for argument in type_parts::<&str>(name).1 {
            self.parameters_of(argument, found);
        }
    }
}

/// A clause or a term that names what a value of a type owns, `consumes
/// Box<u32>(b);` or `unfold(Box<u32>(b))`, written as the resources that
/// type's value holds.
struct Writer<'a> {
    types: Ownership<'a>,
    /// A qualified Rust path names one datatype in a constructor or pattern.
    enum_paths: BTreeSet<&'a str>,
    /// Emit generated declarations in name order. An expanded proof can
    /// mention a nested owner before its enclosing type's definition does.
    definitions: BTreeMap<String, Vec<Spanned>>,
    pending: Vec<(String, Owned)>,
    /// The type parameters whose abstract type resource, `T(v)`, is named.
    abstract_owners: BTreeSet<String>,
}

impl Writer<'_> {
    /// The resource that names what `owned` owns, `Box_A3_u32` or `T`, noted
    /// to be defined; `None` for one no single resource names.
    fn resource(&mut self, owned: &Owned) -> Option<String> {
        match owned {
            Owned::Abstract(parameter) => {
                self.abstract_owners.insert(parameter.clone());
                Some(parameter.clone())
            }
            Owned::Declared(name) | Owned::Enum { name, .. } => {
                if let std::collections::btree_map::Entry::Vacant(slot) =
                    self.definitions.entry(name.clone())
                {
                    slot.insert(Vec::new());
                    self.pending.push((name.clone(), owned.clone()));
                }
                Some(name.clone())
            }
            Owned::Nothing | Owned::Fields(_) => None,
        }
    }

    /// The type application at `index`, `TYPE(`, if it is one whose value
    /// owns something a resource names: what it owns and the index of its
    /// `(`. The head of a declaration, `fn f<T>(`, and a call of a name that
    /// is no type are none.
    fn application(&self, source: &[Spanned], index: usize) -> Option<(Owned, usize)> {
        if index > 0 && matches!(&source[index - 1].0, Token::Dot | Token::ColonColon)
            || index > 0
                && ["fn", "resource", "impl", "type", "struct"]
                    .iter()
                    .any(|keyword| is_ident(source.get(index - 1), keyword))
        {
            return None;
        }
        if !matches!(source[index].0, Token::Ident(_)) {
            return None;
        }
        let mut at = index;
        let mut pending = 0usize;
        let name = type_at(source, &mut at, &mut pending)?;
        if pending != 0 || source.get(at).map(|(token, _)| token) != Some(&Token::LParen) {
            return None;
        }
        Some((self.types.owned(&name)?, at))
    }

    fn enum_path(&self, source: &[Spanned], index: usize) -> Option<(String, usize)> {
        use crate::languages::rust::names;
        if self.enum_paths.is_empty()
            || index > 0 && matches!(source[index - 1].0, Token::ColonColon)
            || !matches!(source.get(index + 1)?.0, Token::ColonColon)
        {
            return None;
        }
        let Token::Ident(root) = &source[index].0 else {
            return None;
        };
        let mut name = names::qualified_name([root.as_str()]);
        let mut at = index + 1;
        while let [(Token::ColonColon, _), (Token::Ident(segment), _), ..] = &source[at..] {
            crate::instrumentation::record_deterministic_work(1);
            names::push_path_segment(&mut name, segment);
            at += 2;
            if self.enum_paths.contains(name.as_str()) {
                return Some((name, at));
            }
        }
        None
    }

    /// Writes `source` to `output`: each clause naming what a type's value
    /// owns as the resources it holds, and each other type application as
    /// the resource that names it. `written` marks the indices of written
    /// function instances' tokens, whose new indices go to `moved`.
    fn write(
        &mut self,
        source: &[Spanned],
        written: &BTreeSet<usize>,
        output: &mut Vec<Spanned>,
        moved: &mut BTreeSet<usize>,
    ) -> Result<(), ClickError> {
        // The receiver of the inherent `impl` block the cursor is in, until
        // its closing brace.
        let mut receiver: Option<(String, usize)> = None;
        let mut index = 0;
        while index < source.len() {
            crate::instrumentation::record_deterministic_work(1);
            if receiver.as_ref().is_some_and(|(_, close)| index > *close) {
                receiver = None;
            }
            if let Some(implementation) = impl_receiver(source, index)
                && implementation.destructor.is_none()
                && let Some(close) = matching(source, implementation.path.end)
            {
                crate::instrumentation::record_deterministic_work(close - index);
                receiver = Some((implementation.name, close));
            }
            if let Some((access, field, ty, semicolon)) = owned_field(
                source,
                index,
                receiver
                    .as_ref()
                    .and_then(|(name, _)| self.types.struct_layouts.get(name)),
            ) && self.types.implicit_field(ty)
                && let Some(owned) = self.types.owned(ty)
                && let Some(resource) = self.resource(&owned)
            {
                for (at, token) in source.iter().enumerate().take(semicolon + 1).skip(index) {
                    if written.contains(&at) {
                        moved.insert(output.len());
                    }
                    output.push(token.clone());
                }
                let position = source[index].1.clone();
                // The type resource is the value's, so a place owned across
                // the call gives up its entry value's and gets its exit
                // value's.
                let accesses = if access == "owns" {
                    vec!["consumes".to_string(), "produces".to_string()]
                } else {
                    vec![access]
                };
                for access in accesses {
                    for token in [
                        Token::Ident(access.clone()),
                        Token::Ident(resource.clone()),
                        Token::LParen,
                        Token::Ident("self".into()),
                        Token::Dot,
                        Token::Ident(field.clone()),
                        Token::RParen,
                        Token::Semicolon,
                    ] {
                        output.push((token, position.clone()));
                    }
                }
                index = semicolon + 1;
                continue;
            }
            let access = &source[index].0;
            let resource_clause = matches!(access, Token::RustLoanMove)
                || matches!(access, Token::Ident(word) if matches!(word.as_str(),
                    "owns" | "views" | "consumes" | "produces" | "projects" | "moves_in" | "moves_out"));
            // A clause, `consumes Wrap<T>(w);`: the resources of what the
            // value owns, each with the clause's access; nothing for a value
            // that owns nothing.
            if resource_clause
                && let Some((owned, open)) = self.application(source, index + 1)
                && matches!(owned, Owned::Nothing | Owned::Fields(_))
                && let Some(close) = matching(source, open)
                && source.get(close + 1).map(|(token, _)| token) == Some(&Token::Semicolon)
            {
                self.validate(source, index + 1, &owned)?;
                // A value a box holds, `*result`, is read through the box as
                // Rust writes it, `result.value`.
                let value = &source[open + 1..close];
                let value = match value {
                    [(Token::Star, _), pointer @ ..] if matches!(owned, Owned::Fields(_)) => {
                        pointer
                    }
                    _ => value,
                };
                let position = source[index].1.clone();
                let start = output.len();
                let mut leaves = Vec::new();
                leaves_of(&owned, &mut Vec::new(), &mut leaves);
                for (fields, leaf) in leaves {
                    let Some(resource) = self.resource(&leaf) else {
                        continue;
                    };
                    output.push((access.clone(), position.clone()));
                    output.push((Token::Ident(resource), position.clone()));
                    output.push((Token::LParen, position.clone()));
                    for _ in 0..fields.len() {
                        output.push((Token::LParen, position.clone()));
                    }
                    output.extend(value.iter().cloned());
                    for field in fields {
                        output.push((Token::RParen, position.clone()));
                        output.push((Token::Dot, position.clone()));
                        output.push((Token::Ident(field), position.clone()));
                    }
                    output.push((Token::RParen, position.clone()));
                    output.push((Token::Semicolon, position.clone()));
                }
                if written.contains(&index) {
                    moved.extend(start..output.len());
                }
                index = close + 2;
                continue;
            }
            // A term, `unfold(Box<u32>(b))`: the resource that names it.
            if let Some((owned, open)) = self.application(source, index)
                && matches!(
                    owned,
                    Owned::Abstract(_) | Owned::Declared(_) | Owned::Enum { .. }
                )
            {
                self.validate(source, index, &owned)?;
                let resource = self.resource(&owned).expect("a resource names it");
                if written.contains(&index) {
                    moved.insert(output.len());
                }
                output.push((Token::Ident(resource), source[index].1.clone()));
                index = open;
                continue;
            }
            if written.contains(&index) {
                moved.insert(output.len());
            }
            if let Some((name, end)) = self.enum_path(source, index) {
                output.push((Token::Ident(name), source[index].1.clone()));
                index = end;
            } else {
                output.push(source[index].clone());
                index += 1;
            }
        }
        Ok(())
    }

    /// A declared type's arguments are each a type: `Box<Integer>(b)` is a
    /// type error where it is written.
    fn validate(&self, source: &[Spanned], index: usize, owned: &Owned) -> Result<(), ClickError> {
        let (Owned::Declared(name) | Owned::Enum { name, .. }) = owned else {
            return Ok(());
        };
        let (base, arguments) = split_type(name);
        for argument in arguments {
            if self.types.owned(&argument).is_some() {
                continue;
            }
            let written = crate::languages::rust::names::display_rust_names(&argument);
            let owner = crate::languages::rust::names::display_rust_names(&base);
            return Err(ClickError::new(format!(
                "{}: `{written}` is not a supported Rust type argument of `{owner}` here",
                source[index].1,
            ))
            .with_kind(ClickErrorKind::Type));
        }
        Ok(())
    }

    /// The definition of the resource instance `name`: the library's
    /// clauses for its type at its arguments, each written as the resources
    /// its value owns.
    fn define(
        &mut self,
        name: &str,
        owned: &Owned,
        position: &SourcePosition,
        output: &mut Vec<Spanned>,
    ) -> Result<(), ClickError> {
        let text = |text: String| -> Result<Vec<Token>, ClickError> {
            Ok(tokenizer::tokenize(&text, None)?.0)
        };
        let (base, arguments) = split_type(name);
        let spelled = |argument: &str| {
            crate::languages::rust::names::display_rust_names(argument).into_owned()
        };
        let mut parameters = Vec::new();
        self.types.parameters_of(name, &mut parameters);
        let mut definition = vec![Token::Ident("resource".into()), Token::Ident(name.into())];
        if !parameters.is_empty() {
            definition.extend(text(format!("<{}>", parameters.join(", ")))?);
        }
        if matches!(owned, Owned::Declared(_))
            && super::rust_reference_authority::abstract_type_resource(&base)
        {
            let instance = instance_name(name, base, &arguments);
            definition.insert(0, Token::Ident("abstract".into()));
            definition.extend(text(format!("(v: {instance});"))?);
            output.extend(
                definition
                    .into_iter()
                    .map(|token| (token, position.clone())),
            );
            return Ok(());
        }
        let mut body = Vec::new();
        match owned {
            Owned::Enum { instance, .. } => {
                // Bind the actual program value. Each arm mentions the
                // resource of its fields, leaving all nested owners folded.
                let declaration = &self.types.enums[instance].declaration;
                definition.extend(text(format!("(p: {instance}) {{ match p {{"))?);
                for variant in &declaration.variants {
                    let bindings = (0..variant.fields.len())
                        .map(|index| format!("payload{index}"))
                        .collect::<Vec<_>>();
                    body.extend(variant_pattern(declaration, variant, &bindings));
                    body.extend([Token::FatArrow, Token::LBrace]);
                    for (field, binding) in variant.fields.iter().zip(bindings) {
                        for (index, field) in self.types.payload_fields(field) {
                            if let Some(ty) = field.resource_type_name() {
                                let value = match index {
                                    Some(i) => format!("{binding}.{i}"),
                                    None => binding.clone(),
                                };
                                body.extend(text(format!("owns {ty}({value});"))?);
                            }
                        }
                    }
                    body.extend([Token::RBrace, Token::Comma]);
                }
                body.push(Token::RBrace);
            }
            _ => {
                let Some(first) = arguments.first() else {
                    return Err(ClickError::new(format!("`{name}` names no type argument")));
                };
                definition.extend(text(format!("(p: *mut {}) {{", spelled(first)))?);
                let arguments = arguments
                    .iter()
                    .map(|argument| text(spelled(argument)))
                    .collect::<Result<Vec<_>, _>>()?;
                let clauses = super::rust_reference_authority::type_resource_clauses(
                    &base,
                    &arguments,
                    &[Token::Ident("p".into())],
                )
                .ok_or_else(|| {
                    ClickError::new(format!("the Click library declares no `type {base}`"))
                })?;
                for mut clause in clauses {
                    if clause.last() != Some(&Token::RBrace) {
                        clause.push(Token::Semicolon);
                    }
                    body.extend(clause);
                }
            }
        }
        definition.extend(body);
        definition.push(Token::RBrace);
        let source = definition
            .into_iter()
            .map(|token| (token, position.clone()))
            .collect::<Vec<_>>();
        let mut moved = BTreeSet::new();
        self.write(&source, &BTreeSet::new(), output, &mut moved)
    }
}

/// Match a Rust program value directly. Unlike a hidden model field,
/// the argument needs no model witnesses. Keep each arm's projections
/// contiguous so opening the owner can select just that arm's clauses.
pub(super) fn guard_payload(
    parameters: &[FunctionParameter],
    body: &mut CompositeResourceBody,
) -> Result<(), ClickError> {
    let Some(matched) = &body.matched else {
        return Ok(());
    };
    let Some((parameter, ClickType::Program(InterfaceType::Parameter(ty)))) = parameters
        .iter()
        .enumerate()
        .find(|(_, parameter)| parameter.name() == matched.field)
        .map(|(index, parameter)| (index, parameter.click_type()))
    else {
        return Ok(());
    };
    if !crate::surface::holds_spec_value(*ty) {
        return Ok(());
    }
    let ty = ty.algebraic_type();
    let matched = body.matched.take().unwrap();
    let value = Box::new(ProgramExpression::Variable(matched.field.into()));
    let mut ranges = BTreeMap::new();
    for arm in matched.arms {
        crate::instrumentation::record_deterministic_work(1);
        let Some(variant) = ty.variant(&arm.variant) else {
            return Err(ClickError::new("unknown resource match variant"));
        };
        if arm.type_name != ty.name()
            || ranges.contains_key(&arm.variant)
            || variant.fields.len() != arm.bindings.len()
        {
            return Err(ClickError::new("invalid resource match pattern"));
        }
        let indices = arm
            .bindings
            .iter()
            .enumerate()
            .map(|(index, name)| (name, index))
            .collect::<BTreeMap<_, _>>();
        if indices.len() != arm.bindings.len()
            || !arm.body.facts.is_empty()
            || !arm.body.children.is_empty()
        {
            return Err(ClickError::new(
                "a program enum resource match holds only its payload resources",
            ));
        }
        let start = body.contains.len();
        for mut clause in arm.body.contains {
            let ResourceClause::Declared {
                name, arguments, ..
            } = &mut clause
            else {
                return Err(ClickError::new(
                    "a program enum resource match holds only its payload resources",
                ));
            };
            if name == "authority" {
                return Err(ClickError::new(
                    "a program enum resource match holds only its payload resources",
                ));
            }
            for argument in arguments {
                crate::instrumentation::record_deterministic_work(1);
                let (binding, projection) = match &*argument {
                    SyntaxTerm::MethodCall {
                        receiver,
                        method,
                        arguments,
                    } if arguments.is_empty()
                        && let Some(index) =
                            crate::surface::tuples::projection_method_index(method) =>
                    {
                        (receiver.as_ref(), Some(index))
                    }
                    binding => (binding, None),
                };
                let index = match binding {
                    SyntaxTerm::Binding(name) | SyntaxTerm::ProgramBinding(name) => {
                        indices.get(name).copied()
                    }
                    _ => None,
                }
                .ok_or_else(|| ClickError::new("expected a program enum payload binding"))?;
                let mut field = ProgramExpression::EnumField {
                    value: value.clone(),
                    variant: arm.variant.clone(),
                    index,
                };
                if let Some(component) = projection {
                    if let Some(product) = ty.resolve_nested_type(&variant.fields[index])
                        && let [constructor] = product.variants()
                        && component < constructor.fields.len()
                    {
                        field = ProgramExpression::EnumField {
                            value: Box::new(field),
                            variant: constructor.name.clone(),
                            index: component,
                        };
                    } else {
                        return Err(ClickError::new("expected a field of a product payload"));
                    }
                }
                *argument = SyntaxTerm::ProgramExpression(field);
            }
            body.contains.push(clause);
        }
        ranges.insert(arm.variant, (start, body.contains.len()));
    }
    if ranges.len() != ty.variants().len() {
        return Err(ClickError::new("non-exhaustive resource match"));
    }
    let mut owners = ranges.iter().filter(|(_, (start, end))| start != end);
    let Some((only, _)) = owners.next() else {
        return Ok(());
    };
    if owners.next().is_some() {
        body.payloads = Some(crate::kernel::ProgramResourceArms::new(parameter, ranges));
    } else {
        // A single owning arm needs only its Boolean guard, which can
        // also be refuted without knowing which empty variant was chosen.
        body.condition = Some(SyntaxProposition::Comparison {
            left: SyntaxTerm::AlgebraicMatch {
                scrutinee: Box::new(SyntaxTerm::ProgramExpression(*value.clone())),
                arms: ty
                    .variants()
                    .iter()
                    .map(|variant| AlgebraicMatchArm {
                        type_name: ty.name().to_string(),
                        variant: variant.name.clone(),
                        bindings: variant
                            .fields
                            .iter()
                            .map(|_| SurfaceBinder::fresh())
                            .collect(),
                        body: crate::surface::bool_literal(&variant.name == only),
                    })
                    .collect(),
            },
            operator: ComparisonOperator::Equal,
            right: crate::surface::bool_literal(true),
        });
    }
    Ok(())
}

/// Each resource `owned` holds, with the fields of the value it is reached
/// through, `T` through `value` for `Wrap<T>`.
fn leaves_of(owned: &Owned, fields: &mut Vec<String>, leaves: &mut Vec<(Vec<String>, Owned)>) {
    match owned {
        Owned::Nothing => {}
        Owned::Fields(owned_fields) => {
            for (field, owned) in owned_fields.iter() {
                fields.push(field.clone());
                leaves_of(owned, fields, leaves);
                fields.pop();
            }
        }
        leaf => leaves.push((fields.clone(), leaf.clone())),
    }
}

/// A clause on a field whose source type is known, `owns self.slot;`.
fn owned_field<'a>(
    source: &[Spanned],
    index: usize,
    receiver: Option<&'a RecordLayout>,
) -> Option<(String, String, &'a str, usize)> {
    let Some((Token::Ident(access), _)) = source.get(index) else {
        return None;
    };
    if !matches!(
        access.as_str(),
        "owns" | "views" | "consumes" | "produces" | "projects" | "moves_in" | "moves_out"
    ) {
        return None;
    }
    let (
        Some((Token::Ident(base), _)),
        Some((Token::Dot, _)),
        Some((Token::Ident(field), _)),
        Some((Token::Semicolon, _)),
    ) = (
        source.get(index + 1),
        source.get(index + 2),
        source.get(index + 3),
        source.get(index + 4),
    )
    else {
        return None;
    };
    if base != "self" {
        return None;
    }
    let ty = receiver?.field(field)?.rust_type()?;
    Some((access.clone(), field.clone(), ty, index + 4))
}

/// Writes each type resource a Rust sidecar names out of the types it names:
/// what a value of each type owns (`Writer`), and a definition of each
/// declared type's resource instance named, from the library's `type`
/// declaration or the imported variants at their arguments.
pub(super) fn write_type_resources(
    tokens: Vec<Token>,
    positions: Vec<SourcePosition>,
    written: BTreeSet<usize>,
    struct_layouts: &BTreeMap<String, RecordLayout>,
    enums: &EnumInstances,
    carriers: &BTreeMap<String, crate::kernel::TypeParameterName>,
    parameters: TypeParameters,
    imported: &BTreeSet<String>,
    defined: &mut BTreeSet<String>,
) -> Result<(Vec<Token>, Vec<SourcePosition>, BTreeSet<usize>), ClickError> {
    let source: Vec<Spanned> = tokens.into_iter().zip(positions).collect();
    let types = Ownership::new(&source, struct_layouts, enums, parameters);
    let (source, written) = super::rust_reference_authority::derive_reference_authority(
        &source,
        &written,
        struct_layouts,
        carriers,
        &types,
    )?;
    let mut output = Vec::with_capacity(source.len());
    let mut moved = BTreeSet::new();
    let mut writer = Writer {
        enum_paths: enums
            .values()
            .map(|instance| {
                instance
                    .declaration
                    .generic
                    .as_deref()
                    .unwrap_or(&instance.declaration.name)
            })
            .filter(|name| name.starts_with("__rust_q"))
            .collect(),
        types,
        definitions: BTreeMap::new(),
        pending: Vec::new(),
        abstract_owners: BTreeSet::new(),
    };
    writer.write(&source, &written, &mut output, &mut moved)?;
    let Some(position) = output.last().map(|(_, position)| position.clone()) else {
        return Ok((Vec::new(), Vec::new(), moved));
    };
    // Each resource instance named is defined, and each one a definition
    // names in turn, a box of a box's inner box. An imported module's
    // definition serves here too.
    while let Some((name, owned)) = writer.pending.pop() {
        if imported.contains(&name) {
            continue;
        }
        let mut definition = Vec::new();
        writer.define(&name, &owned, &position, &mut definition)?;
        defined.insert(name.clone());
        writer.definitions.insert(name, definition);
    }
    output.extend(writer.definitions.into_values().flatten());
    // A type parameter's abstract type resource: what a value of it owns,
    // opaque in generic code, which only contracts move.
    for parameter in writer.abstract_owners.difference(&writer.types.declared) {
        if imported.contains(parameter) {
            continue;
        }
        defined.insert(parameter.clone());
        output.extend(
            tokenizer::tokenize(
                &format!("abstract resource {parameter}<{parameter}>(v: {parameter});"),
                None,
            )?
            .0
            .into_iter()
            .map(|token| (token, position.clone())),
        );
    }
    let (tokens, positions) = output.into_iter().unzip();
    Ok((tokens, positions, moved))
}

/// Isolate a resource declaration from the Rust library and file imports.
#[cfg(test)]
fn enum_resource_parser(source: &str, ty: &crate::kernel::AlgebraicType) -> Parser {
    let mut parser = Parser::new(source).unwrap();
    parser.language = SourceLanguage::Rust;
    parser.rust_enum_types.insert(
        ty.name().to_string(),
        crate::kernel::TypeParameterName::of(ty),
    );
    parser
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/parser/rust_type_resources/tests.rs");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_binder_that_spells_an_instance_keeps_its_identity() {
        use crate::languages::rust::names;
        let source = "fn keep<T_A1_X>(v: Box<T_A1_X>) -> Box<T_A1_X> { ensures result == v; }
            extern fn keep<Box_A3_u32>(v: Box<Box<u32>>) -> Box<Box<u32>> {}";
        for copy in [false, true] {
            let key = names::scoped_parameter("T_A1_X", copy);
            let bounds = BTreeMap::from([(
                "keep".into(),
                copy.then(|| key.clone()).into_iter().collect(),
            )]);
            let (tokens, positions) = tokenizer::tokenize(source, None).unwrap();
            let (tokens, positions) = scope_copy_parameters(tokens, positions, &bounds).unwrap();
            let expected = source.replace("T_A1_X", &key);
            assert_eq!(tokens, tokenizer::tokenize(&expected, None).unwrap().0);
            let mut declared = BTreeSet::new();
            declare_parameters(
                &tokens.into_iter().zip(positions).collect::<Vec<_>>(),
                &BTreeMap::new(),
                &EnumInstances::default(),
                &mut declared,
            );
            assert_eq!(declared, BTreeSet::from([key]));
        }
    }

    #[test]
    fn omitted_copy_bounds_belong_to_the_selected_method_and_impl() {
        use crate::languages::rust::names;
        let t = names::scoped_parameter("T", true);
        let u = names::scoped_parameter("U", true);
        let mut cell = names::path_name(&["cells", "Cell"]);
        names::push_type_argument(&mut cell, &t);
        let mut reader = names::path_name(&["cells", "Read"]);
        names::push_type_argument(&mut reader, &t);
        let other = names::path_name(&["cells", "Other"]);
        let bounds = BTreeMap::from([
            (
                names::trait_method_name(&cell, &reader, "get"),
                BTreeSet::from([t.clone()]),
            ),
            (
                names::inherent_method_name(Some(&other), &other, "get"),
                BTreeSet::from([u.clone()]),
            ),
        ]);
        let source = "impl<T> cells::Read<T> for cells::Cell<T> { fn get(&self) -> T {} }
            impl<T> cells::Cell<T> { fn get(&self) -> T {} }
            impl cells::Other { fn get<U>(&self, x: U) -> U {} }";
        let (tokens, positions) = tokenizer::tokenize(source, None).unwrap();
        let (actual, _) = scope_copy_parameters(tokens, positions, &bounds).unwrap();
        let expected = format!(
            "impl<{t}> cells::Read<{t}> for cells::Cell<{t}> {{ fn get(&self) -> {t} {{}} }}
            impl<T> cells::Cell<T> {{ fn get(&self) -> T {{}} }}
            impl cells::Other {{ fn get<{u}>(&self, x: {u}) -> {u} {{}} }}"
        );
        assert_eq!(actual, tokenizer::tokenize(&expected, None).unwrap().0);
    }

    fn written(source: &str) -> Result<Vec<Token>, ClickError> {
        let (tokens, positions) = tokenizer::tokenize(source, None).unwrap();
        write_type_resources(
            tokens,
            positions,
            BTreeSet::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
            TypeParameters::default(),
            &BTreeSet::new(),
            &mut BTreeSet::new(),
        )
        .map(|(tokens, _, _)| tokens)
    }

    #[test]
    fn a_program_resource_uses_the_matched_parameter_and_written_arm_order() {
        use crate::kernel::{
            AlgebraicTerm, AlgebraicTermNode, AlgebraicType, AlgebraicValue, AlgebraicValueType,
            AlgebraicVariantType, ProgramType, ProgramValue, PureFactContext, ResourceFieldValues,
            test_terms as t,
        };
        let ty = AlgebraicType::with_imports(
            "Choice".into(),
            vec![],
            [("Empty", 0), ("One", 1), ("Both", 2)]
                .map(|(name, count)| AlgebraicVariantType {
                    name: name.to_owned(),
                    fields: vec![AlgebraicValueType::Program(ProgramType::Int32); count],
                })
                .into(),
            [],
        )
        .unwrap();
        let parse = |body: &str| {
            let source = format!("resource slot(tag: i32, x: Choice) {{ {body} }}");
            enum_resource_parser(&source, &ty).parse_resource_definition(false)
        };
        let body = "match x {
            Choice::Both(a, b) => { owns item(a); owns item(b); },
            Choice::Empty => {},
            Choice::One(v) => { owns item(v); },
        }";
        let parsed = parse(body).unwrap();
        let arms = parsed
            .composite_body
            .as_ref()
            .unwrap()
            .payloads
            .as_ref()
            .unwrap();
        let select = |variant: &str, count| {
            let value = AlgebraicTerm {
                algebraic_type: ty.clone(),
                node: AlgebraicTermNode::Constructor {
                    variant: variant.to_owned(),
                    fields: (0..count)
                        .map(|i| AlgebraicValue::Program(t::int32_literal_value(i)))
                        .collect(),
                },
            };
            let arguments = ResourceFieldValues::from(vec![
                AlgebraicValue::Program(t::int32_literal_value(7)),
                AlgebraicValue::Program(ProgramValue::Parameter(Box::new(value))),
            ]);
            arms.select(&arguments, &PureFactContext::new())
        };
        assert_eq!(select("One", 1), Some(2..3));
        assert_eq!(select("Both", 2), Some(0..2));
        assert_eq!(select("Empty", 0), Some(2..2));
        assert!(parse(&body.replace("owns item(b)", "owns item(v)")).is_err());
        assert!(parse(&body.replace("Both(a, b)", "Both(a, a)")).is_err());
        assert!(parse(&format!("owns item(tag); {body}")).is_err());
    }

    // A box holds a struct of the crate, a scalar, another box, or a type
    // parameter some function declares. Any other name, such as Click's
    // `Integer`, is a type error where the box is written, not a type
    // parameter for lowering to refuse.
    #[test]
    fn a_box_of_a_name_no_function_declares_is_a_type_error() {
        let declared = "fn f<T>(b: Box<T>) -> T { consumes Box<T>(b); }\n";
        assert!(written(declared).is_ok());
        let error = written(&format!(
            "{declared}fn g(b: Box<u64>) -> u64 {{\n    consumes Box<Integer>(b);\n}}\n"
        ))
        .unwrap_err();
        assert_eq!(error.kind(), ClickErrorKind::Type, "{error:?}");
        let message = error.to_string();
        assert!(
            message.contains("line 3")
                && message.contains("`Integer` is not a supported Rust type argument of `Box`"),
            "{message}"
        );
    }

    #[test]
    fn a_nested_library_owner_uses_its_declared_name() {
        assert!(written("fn f<T>(v: Vec<Vec<T>>) { consumes Vec<Vec<T>>(v); }").is_ok());
        for (written_type, instance) in [("u64", "usize"), ("isize", "i64")] {
            let source = |ty| format!("fn f(v: Vec<{ty}>) {{ consumes Vec<{ty}>(v); }}");
            let owner = |ty| {
                let tokens = written(&source(ty)).unwrap();
                let at = tokens
                    .iter()
                    .position(|t| *t == Token::Ident("consumes".into()))
                    .unwrap();
                tokens[at + 1].clone()
            };
            assert_eq!(owner(written_type), owner(instance));
        }
        for argument in ["Integer", "other::Vec<u32>"] {
            let source = format!("fn f(v: Vec<u32>) {{ consumes Vec<{argument}>(v); }}");
            let error = written(&source).unwrap_err();
            assert_eq!(error.kind(), ClickErrorKind::Type);
            assert!(
                error.message().contains("type argument of `Vec`"),
                "{error}"
            );
        }
    }
}
