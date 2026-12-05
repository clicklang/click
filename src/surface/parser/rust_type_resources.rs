//! The type resources of a Rust sidecar's box and option-of-box places,
//! written into its tokens after its derived authority.
//!
//! A type resource is the resource a value of a type holds: the library
//! declares `Box<T>`'s, `type Box<T> { owns allocation(self, sizeof(T)); owns
//! *self; }`, and an option of a box, stored as the box's address or null,
//! holds the box's when it is `Some`. Each is an ordinary resource,
//! written out at each struct a sidecar boxes, `Box<boxed::Cell>` and
//! `Option<Box<boxed::Cell>>` named by the generic resource instance names:
//!
//! - holding a struct field that holds a box or an option of one, `owns
//!   self.slot;`, holds its value's type resource too, `owns
//!   Option<Box<box_fields::Cell>>(self.slot);`, with the clause's own
//!   access;
//! - a sidecar names a type resource as that type applied to the value,
//!   `unfold(Option<Box<box_fields::Cell>>(self.slot))`;
//! - each one named is defined: `Box<R>` by the library's clauses at `R`,
//!   and `Option<Box<R>>` as `if p != 0 { owns Box<R>(p); }`.
//!
//! Every other token is kept, with its position.

use super::rust_reference_authority::{inherent_impl_at, path_type_name, type_resource_clauses};
use super::rust_trait_objects::{Spanned, is_ident, matching};
use super::*;
use crate::languages::interface::RecordLayout;

/// The type resource of a box of the struct `record`, or of an option of
/// one: its resource name.
fn resource_name(record: &str, optional: bool) -> String {
    use crate::languages::rust::names::push_type_argument;

    let mut boxed = String::from("Box");
    push_type_argument(&mut boxed, record);
    if optional {
        let mut option = String::from("Option");
        push_type_argument(&mut option, &boxed);
        option
    } else {
        boxed
    }
}

/// The sidecar's type parameters.
struct TypeParameters {
    /// Every name a function or `impl` head declares as a type parameter.
    declared: BTreeSet<String>,
    /// Those its functions bound by `Copy`, whose values own nothing.
    copy: BTreeSet<String>,
}

/// The type parameters the sidecar's function and `impl` heads declare, and
/// those bound by `Copy`. Click names a type parameter by its name alone, so
/// a name is `Copy` in every function or in none. A written library
/// instance's head, `extern fn Box::new<T>`, declares its parameters but
/// bounds nothing and is not read for `Copy`.
fn type_parameters(source: &[Spanned]) -> Result<TypeParameters, ClickError> {
    let token = |at: usize| source.get(at).map(|(token, _)| token);
    let mut copy = BTreeMap::<String, SourcePosition>::new();
    let mut owning = BTreeMap::<String, SourcePosition>::new();
    let mut declared = BTreeSet::<String>::new();
    for index in 0..source.len() {
        let external = index > 0 && is_ident(source.get(index - 1), "extern");
        let open = if is_ident(source.get(index), "fn") {
            // `fn path::name<...>(`: the list after the path.
            let mut at = index + 1;
            while matches!(token(at), Some(Token::Ident(_) | Token::ColonColon)) {
                at += 1;
            }
            at
        } else if is_ident(source.get(index), "impl") {
            index + 1
        } else {
            continue;
        };
        if token(open) != Some(&Token::LessThan) {
            continue;
        }
        let Some(close) = matching(source, open) else {
            continue;
        };
        let mut at = open + 1;
        while at < close {
            let Some((Token::Ident(name), position)) = source.get(at) else {
                at += 1;
                continue;
            };
            declared.insert(name.clone());
            let mut bounded_copy = false;
            at += 1;
            if token(at) == Some(&Token::Colon) {
                at += 1;
                while at < close && token(at) != Some(&Token::Comma) {
                    bounded_copy |= is_ident(source.get(at), "Copy");
                    at += 1;
                }
            }
            if external {
                // Read for its declared names only.
            } else if bounded_copy {
                copy.insert(name.clone(), position.clone());
            } else {
                owning.insert(name.clone(), position.clone());
            }
            if token(at) == Some(&Token::Comma) {
                at += 1;
            }
        }
    }
    if let Some((name, position)) = owning.iter().find(|(name, _)| copy.contains_key(*name)) {
        return Err(super::rust_trait_objects::error_at(
            position,
            format!(
                "type parameter `{name}` is `Copy` in one function and not in another; Click \
                 names a type parameter by its name, so give the two different names"
            ),
        ));
    }
    Ok(TypeParameters {
        declared,
        copy: copy.into_keys().collect(),
    })
}

/// What a value of a type owns, as a clause names it.
enum TypeOwner {
    /// Nothing: a scalar, or a crate struct that holds no box.
    Nothing,
    /// A type parameter's abstract type resource, `T(v)`.
    Abstract(String),
    /// An instance of a generic crate struct one of whose fields is a value
    /// of a type parameter, `Wrap<T>(w)`: its derived type resource.
    Struct(DerivedStruct),
}

/// A type argument of a generic struct's instance, as what its value owns.
#[derive(Clone, Debug, Eq, PartialEq)]
enum OwnedArgument {
    /// Nothing: a scalar, a `Copy` type parameter or a crate struct.
    Nothing,
    /// A type parameter's abstract type resource, `T`.
    Abstract(String),
    /// A box of the type named, its type resource `Box<R>`.
    Box(String),
}

/// The derived type resource of a generic crate struct's instance: what
/// each field owns, the field holding a value of a type argument owning what
/// that argument's value owns. It is transparent: `Wrap<T>(w)` is written as
/// its fields' resources, `T(w.value)`.
#[derive(Clone, Debug, Eq, PartialEq)]
struct DerivedStruct {
    fields: Vec<(String, OwnedArgument)>,
}

/// A type argument written at `source`, `T`, `u32`, `m::Cell` or
/// `Box<u32>`: its importer name and what its value owns.
fn type_argument(
    source: &[Spanned],
    struct_layouts: &BTreeMap<String, RecordLayout>,
    parameters: &TypeParameters,
) -> Option<(String, OwnedArgument)> {
    let path = source
        .iter()
        .map(|(token, _)| token.clone())
        .collect::<Vec<_>>();
    if let Some(name) = path_type_name(&path) {
        let owned = if abstract_box_argument(&name, struct_layouts, parameters)
            && !parameters.copy.contains(&name)
        {
            OwnedArgument::Abstract(name.clone())
        } else {
            OwnedArgument::Nothing
        };
        return Some((name, owned));
    }
    // A box, `Box<R>`, of a scalar or a crate struct.
    if is_ident(source.first(), "Box")
        && matches!(source.get(1), Some((Token::LessThan, _)))
        && matches!(source.last(), Some((Token::GreaterThan, _)))
    {
        let (inner, _) = type_argument(&source[2..source.len() - 1], struct_layouts, parameters)?;
        return Some((resource_name(&inner, false), OwnedArgument::Box(inner)));
    }
    None
}

/// The generic crate structs' own layouts, by path: each one's type
/// parameters and its layout at them, for a struct one of whose fields is a
/// value of a type parameter, `Wrap<T>`'s `value`.
type GenericLayouts<'a> = BTreeMap<String, (Vec<String>, &'a RecordLayout)>;

fn generic_layouts(struct_layouts: &BTreeMap<String, RecordLayout>) -> GenericLayouts<'_> {
    struct_layouts
        .iter()
        .filter(|(_, layout)| {
            layout
                .fields()
                .values()
                .any(|field| matches!(field.interface_type(), InterfaceType::Parameter(_)))
        })
        .map(|(name, layout)| {
            let (path, own) = crate::languages::rust::names::split_type_arguments(name);
            (path, (own, layout))
        })
        .collect()
}

/// The derived type resource of the generic crate struct at `path` applied
/// to the arguments between `open` and `close`, or `None` when no field of
/// the struct is a value of a type parameter whose argument owns anything.
fn derived_struct(
    source: &[Spanned],
    path: &[Token],
    open: usize,
    close: usize,
    struct_layouts: &BTreeMap<String, RecordLayout>,
    generics: &GenericLayouts<'_>,
    parameters: &TypeParameters,
) -> Option<DerivedStruct> {
    let base = path_type_name(path)?;
    // The argument list with each `>>` as two `>`, without the outer `<` and
    // `>`: `Wrap<Box<u32>>`'s is `Box < u32 >`.
    let mut list = Vec::new();
    for spanned in &source[open + 1..=close] {
        match spanned {
            (Token::ShiftRight, position) => {
                list.push((Token::GreaterThan, position.clone()));
                list.push((Token::GreaterThan, position.clone()));
            }
            other => list.push(other.clone()),
        }
    }
    list.pop();
    let mut arguments = Vec::new();
    let mut start = 0;
    let mut depth = 0usize;
    for at in 0..=list.len() {
        match list.get(at).map(|(token, _)| token) {
            Some(Token::LessThan) => depth += 1,
            Some(Token::GreaterThan) => depth = depth.checked_sub(1)?,
            Some(Token::Comma) if depth == 0 => {
                arguments.push(type_argument(&list[start..at], struct_layouts, parameters)?);
                start = at + 1;
            }
            None => arguments.push(type_argument(&list[start..at], struct_layouts, parameters)?),
            _ => {}
        }
    }
    // The struct's generic layout, at its own parameters: which field holds
    // a value of which parameter.
    let (own, generic) = generics
        .get(&base)
        .filter(|(own, _)| own.len() == arguments.len())?;
    // A struct holding a box, a list's node, owns what its box owns in turn,
    // a recursive resource that is not derived yet: its sidecar states it.
    if generic
        .fields()
        .values()
        .any(|field| field.boxed().is_some() || field.interface_type().is_pointer())
    {
        return None;
    }
    let fields = generic
        .fields_in_order()
        .into_iter()
        .filter_map(|(field, layout)| match layout.interface_type() {
            InterfaceType::Parameter(parameter) => {
                let index = own.iter().position(|name| name == parameter.term_name())?;
                let owned = arguments.get(index)?.1.clone();
                (owned != OwnedArgument::Nothing).then(|| (field.to_string(), owned))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    (!fields.is_empty()).then_some(DerivedStruct { fields })
}

/// A clause naming what a value of a type owns, `consumes T(x);`, at the
/// cursor: what the type owns, the index of its `(`, and of its `;`. A box's
/// type resource, `Box<R>(b)`, and a declared resource are not one.
fn type_applied_clause(
    source: &[Spanned],
    index: usize,
    struct_layouts: &BTreeMap<String, RecordLayout>,
    generics: &GenericLayouts<'_>,
    declared: &BTreeSet<String>,
    parameters: &TypeParameters,
) -> Option<(TypeOwner, usize, usize)> {
    let token = |at: usize| source.get(at).map(|(token, _)| token);
    let Some(Token::Ident(access)) = token(index) else {
        return None;
    };
    if !matches!(access.as_str(), "owns" | "views" | "consumes" | "produces") {
        return None;
    }
    let start = index + 1;
    let mut at = start;
    while matches!(token(at), Some(Token::Ident(_) | Token::ColonColon)) {
        at += 1;
    }
    let path_end = at;
    // A generic struct's instance, `generic_stack::Node<T>`: its arguments.
    let generic = token(at) == Some(&Token::LessThan) && !is_ident(source.get(start), "Box");
    if generic {
        let mut depth = 0usize;
        loop {
            match token(at)? {
                Token::LessThan => depth += 1,
                Token::GreaterThan => depth -= 1,
                Token::ShiftRight => depth = depth.checked_sub(2)?,
                Token::Ident(_) | Token::ColonColon | Token::Comma => {}
                _ => return None,
            }
            at += 1;
            if depth == 0 {
                break;
            }
        }
    }
    if token(at) != Some(&Token::LParen) || path_end == start {
        return None;
    }
    let path = source[start..path_end]
        .iter()
        .map(|(token, _)| token.clone())
        .collect::<Vec<_>>();
    let name = path_type_name(&path)?;
    // An instance of a generic crate struct owns what its fields' values
    // own, its derived type resource; any other crate struct owns nothing
    // here, as a struct's box did before.
    let owner = if generic && path.len() > 1 {
        match derived_struct(
            source,
            &path,
            path_end,
            at - 1,
            struct_layouts,
            generics,
            parameters,
        ) {
            Some(derived) => TypeOwner::Struct(derived),
            None => TypeOwner::Nothing,
        }
    } else if super::rust_syntax::rust_scalar_type(&name).is_some()
        || struct_layouts.contains_key(&name)
        || parameters.copy.contains(&name)
    {
        TypeOwner::Nothing
    } else if !generic
        && path.len() == 1
        && abstract_box_argument(&name, struct_layouts, parameters)
        && !declared.contains(&name)
    {
        // A bare name, `T(x)`: a name with type arguments, `Option<...>(o)`,
        // is a type's resource, never a type parameter's.
        TypeOwner::Abstract(name)
    } else {
        return None;
    };
    let close = matching(source, at)?;
    (token(close + 1) == Some(&Token::Semicolon)).then_some((owner, at, close + 1))
}

/// Whether a boxed type's name is a type parameter, `T`: one a function or
/// `impl` head of the sidecar declares, not a crate struct or scalar.
fn abstract_box_argument(
    name: &str,
    struct_layouts: &BTreeMap<String, RecordLayout>,
    parameters: &TypeParameters,
) -> bool {
    parameters.declared.contains(name)
        && !struct_layouts.contains_key(name)
        && super::rust_syntax::rust_scalar_type(name).is_none()
}

/// A written type resource at the cursor, `Box<R>(`, `Box<Box<R>>(` or
/// `Option<Box<R>>(`: the boxed type `R`, a box's own name for a box of a
/// box, whether it is an option, and the index of its `(`. A boxed type that
/// is none of these is an error.
fn written_type_resource(
    source: &[Spanned],
    index: usize,
    struct_layouts: &BTreeMap<String, RecordLayout>,
    parameters: &TypeParameters,
) -> Result<Option<(String, bool, usize)>, ClickError> {
    let token = |at: usize| source.get(at).map(|(token, _)| token);
    let box_at =
        |at: usize| is_ident(source.get(at), "Box") && token(at + 1) == Some(&Token::LessThan);
    let (optional, mut at) = if is_ident(source.get(index), "Option")
        && token(index + 1) == Some(&Token::LessThan)
        && box_at(index + 2)
    {
        (true, index + 4)
    } else if box_at(index) {
        (false, index + 2)
    } else {
        return Ok(None);
    };
    // A box of a box, `Box<Box<u32>>`: each further `Box<` nests one more.
    let mut boxes = 1usize;
    while !optional && box_at(at) {
        boxes += 1;
        at += 2;
    }
    let start = at;
    while matches!(token(at), Some(Token::Ident(_) | Token::ColonColon)) {
        at += 1;
    }
    let path = source[start..at]
        .iter()
        .map(|(token, _)| token.clone())
        .collect::<Vec<_>>();
    let Some(innermost) = path_type_name(&path) else {
        return Ok(None);
    };
    // The outer box holds each inner box, named as its resource is.
    let record = (1..boxes).fold(innermost.clone(), |inner, _| resource_name(&inner, false));
    // One `>` for each box and one for an option, a `>>` closing two.
    let mut open = boxes + usize::from(optional);
    while open > 0 {
        match token(at) {
            Some(Token::GreaterThan) => open -= 1,
            Some(Token::ShiftRight) if open >= 2 => open -= 2,
            _ => return Ok(None),
        }
        at += 1;
    }
    if token(at) != Some(&Token::LParen) {
        return Ok(None);
    }
    // A box of a crate struct, of a scalar, `Box<u64>`, or of a type
    // parameter, `Box<T>`.
    if !(struct_layouts.contains_key(&innermost)
        || super::rust_syntax::rust_scalar_type(&innermost).is_some()
        || (!optional && abstract_box_argument(&innermost, struct_layouts, parameters)))
    {
        let written = crate::languages::rust::names::display_rust_names(&innermost);
        let option = if optional {
            "; an option of a box holds no type parameter"
        } else {
            ""
        };
        return Err(ClickError::new(format!(
            "{}: `{written}` is not a type a box can hold here: a box holds a struct of the \
             crate, a Rust scalar such as u32, another box, or a type parameter a \
             function of this file declares{option}",
            source[start].1
        ))
        .with_kind(ClickErrorKind::Type));
    }
    Ok(Some((record, optional, at)))
}

/// `Option<Box<R>>::None` or `Option<Box<R>>::Some` at the cursor: whether
/// it is `Some`, and the index of the variant's name. An option of a box is
/// the box's address, or null, so `None` is `0` and `Some(b)` is `(b)`.
fn option_box_variant(source: &[Spanned], index: usize) -> Option<(bool, usize)> {
    let token = |at: usize| source.get(at).map(|(token, _)| token);
    if !(is_ident(source.get(index), "Option")
        && token(index + 1) == Some(&Token::LessThan)
        && is_ident(source.get(index + 2), "Box")
        && token(index + 3) == Some(&Token::LessThan))
    {
        return None;
    }
    // The boxed type may have arguments of its own, `Node<T>`: read to the
    // `>` that closes `Option`.
    let mut at = index + 4;
    let mut depth = 2usize;
    while depth > 0 {
        match token(at)? {
            Token::LessThan => depth += 1,
            Token::GreaterThan => depth -= 1,
            Token::ShiftRight => depth = depth.checked_sub(2)?,
            Token::Ident(_) | Token::ColonColon | Token::Comma => {}
            _ => return None,
        }
        at += 1;
    }
    if token(at) != Some(&Token::ColonColon) {
        return None;
    }
    let some = match token(at + 1) {
        Some(Token::Ident(variant)) if variant == "None" => false,
        Some(Token::Ident(variant)) if variant == "Some" => {
            if token(at + 2) != Some(&Token::LParen) {
                return None;
            }
            true
        }
        _ => return None,
    };
    Some((some, at + 1))
}

/// Whether the struct `record` holds no box of its own: its box's type
/// resource is then its allocation and its bytes. A struct that holds a box,
/// a list's node, needs its own type resource, which is not derived yet.
fn flat_record(record: &str, struct_layouts: &BTreeMap<String, RecordLayout>) -> bool {
    struct_layouts.get(record).is_some_and(|layout| {
        layout
            .fields()
            .values()
            .all(|field| field.boxed().is_none())
    })
}

/// `access self.field;` at the cursor, where the receiver's field holds a
/// box or an option of one: the access, the field, the box's struct and
/// whether it is an option, and the index of the `;`.
fn owned_box_field(
    source: &[Spanned],
    index: usize,
    receiver: Option<&RecordLayout>,
    struct_layouts: &BTreeMap<String, RecordLayout>,
) -> Option<(String, String, String, bool, usize)> {
    let Some((Token::Ident(access), _)) = source.get(index) else {
        return None;
    };
    if !matches!(access.as_str(), "owns" | "views" | "consumes" | "produces") {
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
    let boxed = receiver?.field(field)?.boxed()?;
    if !flat_record(&boxed.record, struct_layouts) {
        return None;
    }
    Some((
        access.clone(),
        field.clone(),
        boxed.record.clone(),
        boxed.optional,
        index + 4,
    ))
}

pub(super) fn write_type_resources(
    tokens: Vec<Token>,
    positions: Vec<SourcePosition>,
    written: BTreeSet<usize>,
    struct_layouts: &BTreeMap<String, RecordLayout>,
) -> Result<(Vec<Token>, Vec<SourcePosition>, BTreeSet<usize>), ClickError> {
    let source: Vec<Spanned> = tokens.into_iter().zip(positions).collect();
    let mut output: Vec<Spanned> = Vec::with_capacity(source.len());
    let mut moved = BTreeSet::new();
    // The type resources named, by struct: whether the box's and whether the
    // option's is named.
    let mut named = BTreeMap::<String, (bool, bool)>::new();
    let mut note = |record: &str, optional: bool| {
        let entry = named.entry(record.to_string()).or_default();
        entry.0 = true;
        entry.1 |= optional;
    };
    // The resources the sidecar declares, which a type's name never shadows.
    let declared = source
        .windows(2)
        .filter_map(|pair| match pair {
            [(Token::Ident(keyword), _), (Token::Ident(name), _)] if keyword == "resource" => {
                Some(name.clone())
            }
            _ => None,
        })
        .collect::<BTreeSet<_>>();
    let parameters = type_parameters(&source)?;
    let generics = generic_layouts(struct_layouts);
    // The type parameters whose abstract type resource, `T(v)`, is named.
    let mut abstract_owners = BTreeSet::<String>::new();
    // The receiver of the inherent `impl` block the cursor is in, until its
    // closing brace.
    let mut receiver: Option<(String, usize)> = None;
    let mut index = 0;
    while index < source.len() {
        crate::instrumentation::record_deterministic_work(1);
        if receiver.as_ref().is_some_and(|(_, close)| index > *close) {
            receiver = None;
        }
        // What a value of a type owns, `consumes T(x);` (`design/abstract-
        // types.md`, section 3): nothing for a scalar or a crate struct that
        // holds no box, whose clause is not written, and for a type parameter
        // its abstract type resource, the resource `T`.
        if let Some((owner, open, semicolon)) = type_applied_clause(
            &source,
            index,
            struct_layouts,
            &generics,
            &declared,
            &parameters,
        ) {
            match owner {
                TypeOwner::Nothing => {
                    index = semicolon + 1;
                    continue;
                }
                TypeOwner::Abstract(parameter) => {
                    output.push(source[index].clone());
                    output.push((Token::Ident(parameter.clone()), source[index + 1].1.clone()));
                    abstract_owners.insert(parameter);
                    index = open;
                    continue;
                }
                TypeOwner::Struct(derived) => {
                    // What each field's value owns, with the clause's access:
                    // `consumes Wrap<T>(w);` is `consumes T(w.value);`.
                    let value = &source[open + 1..semicolon - 1];
                    for (field, owned) in &derived.fields {
                        let resource = match owned {
                            OwnedArgument::Nothing => continue,
                            OwnedArgument::Abstract(parameter) => {
                                abstract_owners.insert(parameter.clone());
                                parameter.clone()
                            }
                            OwnedArgument::Box(record) => {
                                note(record, false);
                                resource_name(record, false)
                            }
                        };
                        let position = source[index].1.clone();
                        output.push(source[index].clone());
                        output.push((Token::Ident(resource), position.clone()));
                        output.push((Token::LParen, position.clone()));
                        output.push((Token::LParen, position.clone()));
                        // A value a box holds, `*result`, is read through
                        // the box as Rust writes it, `result.value`.
                        let value = match value {
                            [(Token::Star, _), pointer @ ..] => pointer,
                            _ => value,
                        };
                        output.extend(value.iter().cloned());
                        output.push((Token::RParen, position.clone()));
                        output.push((Token::Dot, position.clone()));
                        output.push((Token::Ident(field.clone()), position.clone()));
                        output.push((Token::RParen, position.clone()));
                        output.push((Token::Semicolon, position));
                    }
                    index = semicolon + 1;
                    continue;
                }
            }
        }
        if inherent_impl_at(&source, index)
            && let Some(open) = (index..source.len()).find(|&at| source[at].0 == Token::LBrace)
            && let Some(close) = matching(&source, open)
        {
            // Finding the block's braces reads its header and its body once.
            crate::instrumentation::record_deterministic_work(close - index);
            let path = source[index + 1..open]
                .iter()
                .map(|(token, _)| token.clone())
                .collect::<Vec<_>>();
            receiver = path_type_name(&path).map(|name| (name, close));
        }
        if let Some((some, variant)) = option_box_variant(&source, index) {
            if !some {
                output.push((Token::Number(0), source[index].1.clone()));
            }
            // `Some`'s parenthesized payload is kept.
            index = variant + 1;
            continue;
        }
        if let Some((record, optional, open)) =
            written_type_resource(&source, index, struct_layouts, &parameters)?
        {
            note(&record, optional);
            let position = source[index].1.clone();
            output.push((Token::Ident(resource_name(&record, optional)), position));
            index = open;
            continue;
        }
        if let Some((access, field, record, optional, semicolon)) = owned_box_field(
            &source,
            index,
            receiver
                .as_ref()
                .and_then(|(name, _)| struct_layouts.get(name)),
            struct_layouts,
        ) {
            for (at, token) in source.iter().enumerate().take(semicolon + 1).skip(index) {
                if written.contains(&at) {
                    moved.insert(output.len());
                }
                output.push(token.clone());
            }
            note(&record, optional);
            let position = source[index].1.clone();
            // The type resource is the value's, so a place owned across the
            // call gives up its entry value's and gets its exit value's.
            let accesses = if access == "owns" {
                vec!["consumes".to_string(), "produces".to_string()]
            } else {
                vec![access]
            };
            for access in accesses {
                for token in [
                    Token::Ident(access.clone()),
                    Token::Ident(resource_name(&record, optional)),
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
        if written.contains(&index) {
            moved.insert(output.len());
        }
        output.push(source[index].clone());
        index += 1;
    }
    // Each type resource named, defined at its struct.
    let Some(position) = output.last().map(|(_, position)| position.clone()) else {
        return Ok((Vec::new(), Vec::new(), moved));
    };
    let text = |text: String| -> Result<Vec<Token>, ClickError> {
        Ok(tokenizer::tokenize(&text, None)?.0)
    };
    // Each type resource named is defined, and each one a definition names in
    // turn, a box of a box's inner box: a worklist over the boxed types.
    let mut pending = named.into_iter().collect::<Vec<_>>();
    let mut defined_boxes = BTreeSet::new();
    let mut defined_options = BTreeSet::new();
    while let Some((record, (_, optional))) = pending.pop() {
        let define_box = defined_boxes.insert(record.clone());
        let define_option = optional && defined_options.insert(record.clone());
        if !define_box && !define_option {
            continue;
        }
        let spelled = crate::languages::rust::names::display_rust_names(&record);
        let record_tokens = text(spelled.to_string())?;
        let clauses = type_resource_clauses(
            "Box",
            std::slice::from_ref(&record_tokens),
            &[Token::Ident("p".into())],
        )
        .ok_or_else(|| ClickError::new("the Click library declares no `type Box<T>`"))?;
        let boxed = resource_name(&record, false);
        let mut definition = vec![Token::Ident("resource".into()), Token::Ident(boxed.clone())];
        // A resource names its type parameters; a box of a type parameter's
        // resource binds it, `resource Box<T><T>(p: *mut T)`.
        if abstract_box_argument(&record, struct_layouts, &parameters) {
            definition.extend([
                Token::LessThan,
                Token::Ident(record.clone()),
                Token::GreaterThan,
            ]);
        }
        definition.extend(text(format!("(p: *mut {spelled}) {{"))?);
        for clause in clauses {
            let block = clause.last() == Some(&Token::RBrace);
            let mut clause = clause
                .into_iter()
                .map(|token| (token, position.clone()))
                .collect::<Vec<_>>();
            if !block {
                clause.push((Token::Semicolon, position.clone()));
            }
            // What the box's value owns, `owns T(*self);`, at the boxed type.
            if let Some((owner, open, _)) = type_applied_clause(
                &clause,
                0,
                struct_layouts,
                &generics,
                &declared,
                &parameters,
            ) {
                match owner {
                    TypeOwner::Nothing => continue,
                    TypeOwner::Abstract(parameter) => {
                        clause.splice(
                            1..open,
                            [(Token::Ident(parameter.clone()), position.clone())],
                        );
                        abstract_owners.insert(parameter);
                    }
                    // A box holds no generic struct's instance here: its
                    // argument is a crate struct, a scalar, a box or a type
                    // parameter.
                    TypeOwner::Struct(_) => continue,
                }
            } else if let Some((inner, inner_optional, open)) =
                written_type_resource(&clause, 1, struct_layouts, &parameters)?
            {
                clause.splice(
                    1..open,
                    [(
                        Token::Ident(resource_name(&inner, inner_optional)),
                        position.clone(),
                    )],
                );
                pending.push((inner, (true, inner_optional)));
            }
            definition.extend(clause.into_iter().map(|(token, _)| token));
        }
        definition.push(Token::RBrace);
        if !define_box {
            definition.clear();
        }
        if define_option {
            definition.extend(text(format!(
                "resource {}(p: *mut {spelled}) {{ if p != 0 {{ owns {boxed}(p); }} }}",
                resource_name(&record, true)
            ))?);
        }
        output.extend(
            definition
                .into_iter()
                .map(|token| (token, position.clone())),
        );
    }
    // A type parameter's abstract type resource: what a value of it owns,
    // opaque in generic code, which only contracts move.
    for parameter in abstract_owners.difference(&declared) {
        output.extend(
            text(format!(
                "abstract resource {parameter}<{parameter}>(v: {parameter});"
            ))?
            .into_iter()
            .map(|token| (token, position.clone())),
        );
    }
    let (tokens, positions) = output.into_iter().unzip();
    Ok((tokens, positions, moved))
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/parser/rust_type_resources/tests.rs");
}

#[cfg(test)]
mod tests {
    use super::*;

    fn written(source: &str) -> Result<Vec<Token>, ClickError> {
        let (tokens, positions) = tokenizer::tokenize(source, None).unwrap();
        write_type_resources(tokens, positions, BTreeSet::new(), &BTreeMap::new())
            .map(|(tokens, _, _)| tokens)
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
                && message.contains("`Integer` is not a type a box can hold"),
            "{message}"
        );
    }
}
