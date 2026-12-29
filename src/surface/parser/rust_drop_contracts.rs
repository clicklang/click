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

/// One indexed drop from a library instance. The bound and projection
/// are ranges in the expanded source, so only the interface chooses the
/// functions that describe live elements and their values.
struct IndexedDrop {
    caller: String,
    element: String,
    at: usize,
    value: std::ops::Range<usize>,
    receiver: String,
    index: String,
    index_type: Token,
    condition: std::ops::Range<usize>,
}

impl IndexedDrop {
    /// consumes C<T>(v);
    /// requires forall (i: I) { bound(v, i) implies drop_ready<T>(project(v, i)) };
    ///
    /// The outer collection supplies exactly this owner. Refuse additional
    /// clauses rather than silently omitting them during composition.
    fn read(
        instance: &[Spanned],
        offset: usize,
        caller: String,
        at: usize,
    ) -> Option<(String, Self)> {
        use Token::*;
        let open = instance[..at].iter().position(|(t, _)| *t == LBrace)?;
        if !is_ident(instance.get(open + 1), "consumes") {
            return None;
        }
        let mut pos = open + 2;
        let mut pending = 0;
        let owner = type_at(instance, &mut pos, &mut pending)?;
        let [
            (LParen, _),
            (Ident(receiver), _),
            (RParen, _),
            (Semicolon, _),
            (Ident(requires), _),
            (Ident(forall), _),
            (LParen, _),
            (Ident(index), _),
            (Colon, _),
            (Ident(ty), _),
            (RParen, _),
            (LBrace, _),
            bound @ ..,
            (Ident(implies), _),
        ] = instance.get(pos..at)?
        else {
            return None;
        };
        if pending != 0
            || requires != "requires"
            || forall != "forall"
            || implies != "implies"
            || receiver == index
            // Lifting a universal out of a match needs an inhabited
            // domain, including when a different arm is selected.
            || super::rust_syntax::rust_scalar_type(ty).is_none()
            || bound.is_empty()
            || bound
                .iter()
                .any(|(t, _)| matches!(t, Semicolon | LBrace | RBrace))
        {
            return None;
        }
        let mut end = at + 2;
        let element = type_at(instance, &mut end, &mut pending)?;
        if pending == 0 {
            if !matches!(instance.get(end), Some((GreaterThan, _))) {
                return None;
            }
            end += 1;
        }
        if !matches!(instance.get(end), Some((LParen, _))) {
            return None;
        }
        let close = matching(instance, end)?;
        if end + 1 == close
            || !matches!(
                &instance[close + 1..],
                [(RBrace, _), (Semicolon, _), (RBrace, _)]
            )
        {
            return None;
        }
        let at = offset + at;
        Some((
            owner,
            Self {
                caller,
                element,
                at,
                value: offset + end + 1..offset + close,
                receiver: receiver.clone(),
                index: index.clone(),
                index_type: Ident(ty.clone()),
                condition: at - bound.len() - 1..at,
            },
        ))
    }

    /// Substitute the collection value and a fresh index, leaving paths
    /// and member names intact.
    fn project(
        &self,
        source: &[Spanned],
        value: &[Spanned],
        index: &Spanned,
        out: &mut Vec<Spanned>,
    ) {
        crate::instrumentation::record_deterministic_work(source.len());
        for (at, token) in source.iter().enumerate() {
            if let Token::Ident(name) = &token.0
                && !(at > 0
                    && matches!(
                        source[at - 1].0,
                        Token::Dot | Token::Arrow | Token::ColonColon
                    ))
                && !matches!(source.get(at + 1), Some((Token::ColonColon, _)))
            {
                if name == &self.receiver {
                    crate::instrumentation::record_deterministic_work(value.len());
                    out.extend_from_slice(value);
                    continue;
                }
                if name == &self.index {
                    out.push(index.clone());
                    continue;
                }
            }
            out.push(token.clone());
        }
    }
}

/// Positions in the expanded source. A generic impl contributes both
/// its original head and each instantiated head.
#[derive(Default)]
pub(super) struct DropContracts {
    pub(super) implementations: Vec<usize>,
    /// Source order for editing, indexed by the consumed resource type for
    /// recursive uses. A use can precede the declaration it needs.
    rules: Vec<IndexedDrop>,
    collections: BTreeMap<String, usize>,
}

impl DropContracts {
    pub(super) fn register(
        &mut self,
        instance: &[Spanned],
        offset: usize,
        caller: String,
        queries: &[usize],
    ) -> Result<(), ClickError> {
        crate::instrumentation::record_deterministic_work(instance.len());
        let &[at] = queries else {
            return Err(error_at(
                &instance[0].1,
                "expected one drop_ready query per collection cleanup contract",
            ));
        };
        let (owner, rule) = IndexedDrop::read(instance, offset, caller, at).ok_or_else(|| {
            error_at(
                &instance[at].1,
                "collection cleanup requires one consumed owner and one indexed drop_ready requirement",
            )
        })?;
        if self.collections.insert(owner, self.rules.len()).is_some() {
            return Err(error_at(
                &instance[at].1,
                "duplicate collection cleanup contract",
            ));
        }
        self.rules.push(rule);
        Ok(())
    }

    pub(super) fn specialize(
        self,
        source: Vec<Spanned>,
        written: BTreeSet<usize>,
        enums: &EnumInstances,
        callbacks: &mut InterfaceCallbacks,
    ) -> Result<(Vec<Spanned>, BTreeSet<usize>), ClickError> {
        if self.rules.is_empty() {
            return Ok((source, written));
        }

        let mut methods = BTreeMap::new();
        for &at in &self.implementations {
            crate::instrumentation::record_deterministic_work(1);
            if let Some((owner, method)) = destructor(&source, at, written.contains(&at))
                && methods.insert(owner, method).is_some()
            {
                return Err(error_at(&source[at].1, "duplicate Destruct contract"));
            }
        }

        // Finish all reads from the source before moving the surviving
        // tokens and transporting the generic pass's instance locations.
        let mut edits = Vec::with_capacity(self.rules.len());
        let mut effects = (0..self.rules.len())
            .map(|_| DropEffects::default())
            .collect::<Vec<_>>();
        for (id, rule) in self.rules.iter().enumerate() {
            let position = &source[rule.at].1;
            let mut guards = ElementGuards {
                source: &source,
                drops: &self,
                outer: rule,
                effects: &mut effects,
                indices: Vec::new(),
                enums,
                methods: &methods,
                position,
            };
            let mut guard = Vec::new();
            guards.write(
                id,
                &rule.element,
                &source[rule.value.clone()],
                0,
                &mut guard,
            )?;
            if effects[id].callbacks.is_empty() {
                return Err(error_at(
                    position,
                    format!(
                        "no consuming destructor in collection element `{}`",
                        display_rust_names(&rule.element)
                    ),
                ));
            }
            if guard.is_empty() {
                guard.push((Token::Ident("true".into()), position.clone()));
            }
            edits.push((rule.at, rule.value.end, guard));
        }
        for (rule, effect) in self.rules.into_iter().zip(effects) {
            callbacks
                .entry(rule.caller)
                .or_default()
                .extend(effect.callbacks);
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

/// Keep the direct call edges even when a nested collection has no
/// precondition. Once its element is known to be unconditional, its
/// other uses can reuse that result without rewalking its descendants.
#[derive(Default)]
struct DropEffects {
    callbacks: BTreeSet<String>,
    unconditional: BTreeSet<String>,
}

/// A cleanup query chooses the checked body at the first Drop on each
/// ownership path. Match the imported constructors above it, with the same
/// payload types used to derive the enum's type resource. A trivial guard
/// still contributes its callback to termination and assumption reporting.
struct ElementGuards<'a> {
    drops: &'a DropContracts,
    outer: &'a IndexedDrop,
    source: &'a [Spanned],
    indices: Vec<(Spanned, Token)>,
    enums: &'a EnumInstances,
    methods: &'a BTreeMap<String, Cow<'a, [Spanned]>>,
    position: &'a SourcePosition,
    effects: &'a mut [DropEffects],
}

impl ElementGuards<'_> {
    /// Append to one buffer across all depths. An empty result denotes true.
    /// Repeated unguarded subtrees need no second traversal. A guarded one
    /// must mention each of its distinct projections in the output.
    fn write(
        &mut self,
        caller: usize,
        owner: &str,
        value: &[Spanned],
        depth: usize,
        out: &mut Vec<Spanned>,
    ) -> Result<(), ClickError> {
        crate::instrumentation::record_deterministic_work(1);
        if self.effects[caller].unconditional.contains(owner) {
            return Ok(());
        }
        let position = self.position;
        let start = out.len();
        if let Some(&id) = self.drops.collections.get(owner) {
            self.effects[caller]
                .callbacks
                .insert(self.drops.rules[id].caller.clone());
            self.write_collection(id, value, depth, out)?;
        } else if let Some(instance) = self.enums.get(owner)
            && !instance.declaration.has_drop
        {
            self.write_match(caller, &instance.declaration, value, depth, out)?;
        } else {
            let method = self.methods.get(owner).ok_or_else(|| {
                let name = display_rust_names(owner);
                error_at(
                    position,
                    format!("missing consuming Destruct contract for `{name}`"),
                )
            })?;
            out.extend(value_guard(method, owner, value, position)?);
            self.effects[caller]
                .callbacks
                .insert(RustDestructor::Glue(owner.to_owned()).contract_name());
        }
        if out.len() == start {
            self.effects[caller].unconditional.insert(owner.to_owned());
        }
        Ok(())
    }

    fn open_index(&self, id: usize, out: &mut Vec<Spanned>) {
        let token = |t| (t, self.position.clone());
        let (name, ty) = &self.indices[id];
        out.extend([
            token(Token::Ident("forall".into())),
            token(Token::LParen),
            name.clone(),
            token(Token::Colon),
            token(ty.clone()),
            token(Token::RParen),
            token(Token::LBrace),
        ]);
    }

    fn write_collection(
        &mut self,
        id: usize,
        value: &[Spanned],
        depth: usize,
        out: &mut Vec<Spanned>,
    ) -> Result<(), ClickError> {
        let rule = &self.drops.rules[id];
        let token = |t| (t, self.position.clone());
        let count = self.indices.len();
        let mut name = format!("element_index{count}");
        while name == self.outer.index || name == self.outer.receiver {
            name.push('_');
        }
        let index = token(Token::Ident(name));
        self.indices.push((index.clone(), rule.index_type.clone()));
        let start = out.len();
        // Directly nested collections keep each quantifier beside its
        // bound. Inside a Boolean arm only the implication goes here.
        if depth == 0 {
            self.open_index(count, out);
        } else {
            out.push(token(Token::LParen));
        }
        rule.project(&self.source[rule.condition.clone()], value, &index, out);
        let mut item = Vec::new();
        rule.project(&self.source[rule.value.clone()], value, &index, &mut item);
        let before = out.len();
        self.write(id, &rule.element, &item, depth, out)?;
        if out.len() == before {
            out.truncate(start);
            self.indices.truncate(count);
        } else {
            out.push(token(if depth == 0 {
                Token::RBrace
            } else {
                Token::RParen
            }));
        }
        Ok(())
    }

    fn write_match(
        &mut self,
        caller: usize,
        declaration: &schema::Enum,
        value: &[Spanned],
        depth: usize,
        out: &mut Vec<Spanned>,
    ) -> Result<(), ClickError> {
        let position = self.position;
        let start = out.len();
        let token = |t| (t, position.clone());
        let word = |s: &str| token(Token::Ident(s.into()));
        let first_index = self.indices.len();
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
                let name = match field {
                    schema::Type::Enum { name } => Cow::Borrowed(name.as_str()),
                    _ if field.is_algebraic_value()
                        && let Some(name) = field.resource_type_name()
                        && self.drops.collections.contains_key(&name) =>
                    {
                        Cow::Owned(name)
                    }
                    _ => continue,
                };
                let before = out.len();
                if before != arm {
                    out.push(word("and"));
                }
                let child = out.len();
                self.write(caller, &name, &[word(binding)], depth + 1, out)?;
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
        if !conditional {
            out.truncate(start);
            return Ok(());
        }
        out.push(token(Token::RBrace));
        out.push(token(Token::RParen));
        // An arm needs a Boolean value. Quantify the fresh indices just
        // outside the outermost match, leaving each bound on the path that
        // owns that collection. An inactive arm ignores the index.
        if depth == 0 && first_index < self.indices.len() {
            let body = out.split_off(start);
            for id in first_index..self.indices.len() {
                self.open_index(id, out);
            }
            out.extend(body);
            out.extend(
                self.indices[first_index..]
                    .iter()
                    .map(|_| token(Token::RBrace)),
            );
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
