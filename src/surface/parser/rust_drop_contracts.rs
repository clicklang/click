//! Specialize a library's `drop_ready<T>(value)` from the checked
//! consuming destructor for T. Index the impl heads visited by generic
//! expansion so that order does not matter. Never read a method's proof.

use super::rust_trait_objects::{Spanned, error_at, is_ident, matching, split_clauses};
use super::rust_type_resources::{signature_type, type_at};
use super::*;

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

        // Only the replacements borrow the source. Move all other tokens
        // once and transport the generic pass's instance locations.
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
            let method = methods.get(&owner).ok_or_else(|| {
                let name = crate::languages::rust::names::display_rust_names(&owner);
                error_at(
                    position,
                    format!("missing consuming Destruct contract for `{name}`"),
                )
            })?;
            let value = &source[end + 1..close];
            let guard = value_guard(&source[*method..], &owner, value, position)?;
            // The contract names both the proof obligation and the body
            // that can run. Keep them together even for a trivial guard.
            callbacks
                .entry(caller)
                .or_default()
                .insert(crate::languages::rust::names::RustDestructor::Glue(owner).contract_name());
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

fn destructor(source: &[Spanned], at: usize, instance: bool) -> Option<(String, usize)> {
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
    Some((name, method + usize::from(external)))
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
        if !result.is_empty() {
            result.push((Token::Ident("and".into()), position.clone()));
        }
        let guard = &clause[1..];
        match guard {
            [(Token::Ident(word), _)] if matches!(word.as_str(), "true" | "false") => {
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
    if result.is_empty() {
        result.push((Token::Ident("true".into()), position.clone()));
    }
    Ok(result)
}
