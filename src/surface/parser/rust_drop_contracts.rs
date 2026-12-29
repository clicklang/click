//! Specialize a library's `drop_ready<T>(value)` from the checked
//! consuming destructors reached through T. Index the impl heads visited
//! by generic expansion so that order does not matter. Keep only the
//! contract for each method, including after proof expansion.

use super::rust_generic_functions::instance_contract;
use super::rust_trait_objects::{Spanned, error_at, is_ident, matching, split_clauses};
use super::rust_type_resources::{signature_type, type_at, variant_pattern};
use super::*;
use crate::languages::rust::{
    EnumInstances,
    names::{RustDestructor, display_rust_names},
    schema,
};
use std::borrow::Cow;

/// Positions in the expanded source. A generic impl contributes both
/// its original head and each instantiated head.
#[derive(Default)]
pub(super) struct DropContracts {
    pub(super) implementations: Vec<usize>,
    /// Template occurrences paired with the library instance that runs the
    /// callback, before replacing each query with its precondition.
    pub(super) requests: Vec<(usize, String)>,
}

impl DropContracts {
    pub(super) fn specialize(
        self,
        source: Vec<Spanned>,
        written: BTreeSet<usize>,
        enums: &EnumInstances,
        callbacks: &mut InterfaceCallbacks,
    ) -> Result<(Vec<Spanned>, BTreeSet<usize>), ClickError> {
        if self.requests.is_empty() {
            return Ok((source, written));
        }

        let mut methods = BTreeMap::new();
        for at in self.implementations {
            crate::instrumentation::record_deterministic_work(1);
            if let Some((owner, method)) = destructor(&source, at, written.contains(&at))
                && methods.insert(owner, method).is_some()
            {
                return Err(error_at(&source[at].1, "duplicate Destruct contract"));
            }
        }

        // Finish all reads from the source before moving the surviving
        // tokens and transporting the generic pass's instance locations.
        let mut edits = Vec::with_capacity(self.requests.len());
        for (at, caller) in self.requests {
            let position = &source[at].1;
            let invalid = || {
                error_at(
                    position,
                    "expected drop_ready<T>(value) in the library interface",
                )
            };
            if edits.last().is_some_and(|(_, close, _)| *close >= at) {
                return Err(invalid());
            }
            let mut end = at + 2;
            let mut pending = 0;
            let owner = type_at(&source, &mut end, &mut pending).ok_or_else(invalid)?;
            if pending == 0 {
                if !matches!(source.get(end), Some((Token::GreaterThan, _))) {
                    return Err(invalid());
                }
                end += 1;
            }
            if !matches!(source.get(end), Some((Token::LParen, _))) {
                return Err(invalid());
            }
            let close = matching(&source, end).ok_or_else(invalid)?;
            let mut guards = ElementGuards {
                enums,
                methods: &methods,
                position,
                callbacks: BTreeSet::new(),
                unconditional: BTreeSet::new(),
            };
            let mut guard = Vec::new();
            guards.write(&owner, &source[end + 1..close], 0, &mut guard)?;
            if guards.callbacks.is_empty() {
                return Err(error_at(
                    position,
                    format!(
                        "no consuming destructor in collection element `{}`",
                        display_rust_names(&owner)
                    ),
                ));
            }
            if guard.is_empty() {
                guard.push((Token::Ident("true".into()), position.clone()));
            }
            callbacks
                .entry(caller)
                .or_default()
                .extend(guards.callbacks);
            edits.push((at, close, guard));
        }

        let mut output = Vec::with_capacity(source.len());
        let mut moved = BTreeSet::new();
        let mut tokens = source.into_iter();
        let mut cursor = 0;
        for (at, close, guard) in edits {
            moved.extend(
                written
                    .range(cursor..at)
                    .map(|i| output.len() + (i - cursor)),
            );
            output.extend(tokens.by_ref().take(at - cursor));
            tokens.nth(close - at);
            output.extend(guard);
            cursor = close + 1;
        }
        moved.extend(written.range(cursor..).map(|i| output.len() + (i - cursor)));
        output.extend(tokens);
        Ok((output, moved))
    }
}

/// A cleanup query chooses the checked body at the first Drop on each
/// ownership path. Match the imported constructors above it, with the same
/// payload types used to derive the enum's type resource. A trivial guard
/// still contributes its callback to termination and assumption reporting.
struct ElementGuards<'a> {
    enums: &'a EnumInstances,
    methods: &'a BTreeMap<String, Cow<'a, [Spanned]>>,
    position: &'a SourcePosition,
    callbacks: BTreeSet<String>,
    unconditional: BTreeSet<String>,
}

impl ElementGuards<'_> {
    /// Append to one buffer across all depths. An empty result denotes true.
    /// Repeated unguarded subtrees need no second traversal. A guarded one
    /// must mention each of its distinct projections in the output.
    fn write(
        &mut self,
        owner: &str,
        value: &[Spanned],
        depth: usize,
        out: &mut Vec<Spanned>,
    ) -> Result<(), ClickError> {
        crate::instrumentation::record_deterministic_work(1);
        if self.unconditional.contains(owner) {
            return Ok(());
        }
        let position = self.position;
        let start = out.len();
        if let Some(instance) = self.enums.get(owner)
            && !instance.declaration.has_drop
        {
            self.write_match(&instance.declaration, value, depth, out)?;
        } else {
            let method = self.methods.get(owner).ok_or_else(|| {
                let name = display_rust_names(owner);
                error_at(
                    position,
                    format!("missing consuming Destruct contract for `{name}`"),
                )
            })?;
            out.extend(value_guard(method, owner, value, position)?);
            self.callbacks
                .insert(RustDestructor::Glue(owner.to_owned()).contract_name());
        }
        if out.len() == start {
            self.unconditional.insert(owner.to_owned());
        }
        Ok(())
    }

    fn write_match(
        &mut self,
        declaration: &schema::Enum,
        value: &[Spanned],
        depth: usize,
        out: &mut Vec<Spanned>,
    ) -> Result<(), ClickError> {
        let position = self.position;
        let start = out.len();
        let token = |t| (t, position.clone());
        let word = |s: &str| token(Token::Ident(s.into()));
        let mut conditional = false;
        out.push(token(Token::LParen));
        out.push(word("match"));
        out.extend_from_slice(value);
        out.push(token(Token::LBrace));
        for variant in &declaration.variants {
            crate::instrumentation::record_deterministic_work(1 + variant.fields.len());
            let bindings = (0..variant.fields.len())
                .map(|field| format!("payload{depth}_{field}"))
                .collect::<Vec<_>>();
            out.extend(
                variant_pattern(declaration, variant, &bindings)
                    .into_iter()
                    .map(token),
            );
            out.push(token(Token::FatArrow));
            // A match arm is a value. Group the whole conjunction so the
            // Rust parser reads it as one Boolean expression.
            out.push(token(Token::LParen));
            let arm = out.len();
            for (field, binding) in variant.fields.iter().zip(&bindings) {
                let schema::Type::Enum { name } = field else {
                    continue;
                };
                let before = out.len();
                if before != arm {
                    out.push(word("and"));
                }
                let child = out.len();
                self.write(name, &[word(binding)], depth + 1, out)?;
                if out.len() == child {
                    out.truncate(before);
                }
            }
            if out.len() == arm {
                out.push(word("true"));
            } else {
                conditional = true;
            }
            out.push(token(Token::RParen));
            out.push(token(Token::Comma));
        }
        if conditional {
            out.push(token(Token::RBrace));
            out.push(token(Token::RParen));
        } else {
            out.truncate(start);
        }
        Ok(())
    }
}

fn destructor(
    source: &[Spanned],
    at: usize,
    instance: bool,
) -> Option<(String, Cow<'_, [Spanned]>)> {
    let mut head = at + 1;
    if matches!(source.get(head), Some((Token::LessThan, _))) {
        head = matching(source, head)? + 1;
    }
    if !is_ident(source.get(head), "Destruct") || !is_ident(source.get(head + 1), "for") {
        return None;
    }
    let mut open = head + 2;
    let name = type_at(source, &mut open, &mut 0)?;
    if !matches!(source.get(open), Some((Token::LBrace, _))) {
        return None;
    }
    // The generic pass writes each instance as an extern method.
    let method = open + 1;
    let external = instance && is_ident(source.get(method), "extern");
    let method = source.get(method + usize::from(external)..)?;
    // An expanded claim can have its own proof inside the clause block.
    // Remove it once for all projections, leaving the original for checking.
    // Other signatures are diagnosed by value_guard only if requested.
    let contract = if matches!(method.get(5), Some((Token::LBrace, _))) {
        instance_contract(&method[..=matching(method, 5)?])
    } else {
        Cow::Borrowed(method)
    };
    Some((name, contract))
}

/// A container supplies exactly the selected owner's resource. Each
/// additional requirement must depend on the value alone. Restrict the
/// grammar so instantiation can neither read a caller's memory nor capture
/// a free name under a quantifier.
fn value_guard(
    method: &[Spanned],
    owner: &str,
    value: &[Spanned],
    position: &SourcePosition,
) -> Result<Vec<Spanned>, ClickError> {
    let refuse = || {
        error_at(
            method.first().map_or(position, |t| &t.1),
            "collection element cleanup requires `fn drop_glue(self)` with only value preconditions and optional `ensures true`",
        )
    };
    if !is_ident(method.first(), "fn")
        || !is_ident(method.get(1), "drop_glue")
        || !matches!(method.get(2), Some((Token::LParen, _)))
        || !is_ident(method.get(3), "self")
        || !matches!(method.get(4), Some((Token::RParen, _)))
        || !matches!(method.get(5), Some((Token::LBrace, _)))
    {
        return Err(refuse());
    }
    let close = matching(method, 5).ok_or_else(refuse)?;
    crate::instrumentation::record_deterministic_work(close);
    let mut result = Vec::new();
    for clause in split_clauses(&method[6..close]) {
        // A value with an empty type resource needs a body-safety claim.
        // The container takes no resources back from the method.
        if clause.len() == 2
            && is_ident(clause.first(), "ensures")
            && is_ident(clause.get(1), "true")
        {
            continue;
        }
        if !is_ident(clause.first(), "requires") {
            return Err(refuse());
        }
        if clause.len() == 2 && is_ident(clause.get(1), "true") {
            continue;
        }
        if !result.is_empty() {
            result.push((Token::Ident("and".into()), position.clone()));
        }
        let guard = &clause[1..];
        match guard {
            [(Token::Ident(word), _)] if word == "false" => {
                result.extend_from_slice(guard);
            }
            [
                (Token::Ident(x), _),
                (Token::EqualEqual | Token::BangEqual, _),
                variant @ ..,
            ] if x == "self" => {
                // A fieldless variant accepts both Pending and Pending().
                let variant = match variant {
                    [path @ .., (Token::LParen, _), (Token::RParen, _)] => path,
                    path => path,
                };
                let [path @ .., (Token::ColonColon, _), (Token::Ident(_), _)] = variant else {
                    return Err(refuse());
                };
                if signature_type(path).as_deref() != Some(owner) {
                    return Err(refuse());
                }
                result.push((Token::LParen, position.clone()));
                result.extend_from_slice(value);
                result.extend_from_slice(&guard[1..]);
                result.push((Token::RParen, position.clone()));
            }
            _ => return Err(refuse()),
        }
    }
    Ok(result)
}
