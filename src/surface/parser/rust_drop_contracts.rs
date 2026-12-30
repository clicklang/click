//! Compose the checked destructors reached from dropped arguments and
//! initialized elements. Each indexed owner supplies its own bound and
//! projection. The active constructor chooses the payloads.

use super::rust_generic_functions::instance_contract;
use super::rust_trait_objects::{Spanned, error_at, is_ident, matching, split_clauses};
use super::rust_type_resources::{signature_type, type_at, variant_pattern};
use super::*;
use crate::languages::rust::{
    EnumInstances,
    names::{RustDestructor, display_rust_names},
    schema,
    standard_library::IndexedOwner,
};
use std::borrow::Cow;
use std::cell::OnceCell;

/// A registered cleanup operation must transfer exactly its receiver.
/// Check the generic signature and clause once, before plugging in types
/// or parameter names. Extra obligations could be lost on nested uses.
pub(super) fn prepare(
    owner: IndexedOwner,
    arguments: &[String],
    contract: &mut Cow<'_, [Spanned]>,
) -> Result<(), ClickError> {
    use Token::*;
    let invalid = || {
        error_at(
            &contract[0].1,
            format!(
                "collection cleanup requires only `drops {}<T>(receiver);` for its by-value receiver",
                owner.name
            ),
        )
    };
    let [element] = arguments else {
        return Err(invalid());
    };
    let [(LParen, _), (Ident(parameter), _), (Colon, _), ..] = contract.as_ref() else {
        return Err(invalid());
    };
    let close = matching(contract, 0).ok_or_else(invalid)?;
    let expected = owner.instance(element);
    let clause = close + 2;
    let mut at = clause + 1;
    let mut pending = 0;
    if signature_type(&contract[3..close]).as_ref() != Some(&expected)
        || !matches!(contract.get(close + 1), Some((LBrace, _)))
        || !is_ident(contract.get(clause), "drops")
        || type_at(contract, &mut at, &mut pending).as_ref() != Some(&expected)
        || pending != 0
        || !matches!(&contract[at..], [(LParen, _), (Ident(value), _), (RParen, _), (Semicolon, _), (RBrace, _)] if parameter == value)
    {
        return Err(invalid());
    }
    contract.to_mut()[clause].0 = Ident("consumes".into());
    Ok(())
}

enum Receiver {
    Collection {
        owner: IndexedOwner,
        element: String,
    },
    Input {
        ty: String,
    },
}

struct DropRule {
    kind: Receiver,
    caller: usize,
    receiver: String,
    /// Insert the guard just before the closing brace.
    at: usize,
}

/// Positions in the expanded source. A generic impl contributes both
/// its original head and each instantiated head.
#[derive(Default)]
pub(super) struct DropContracts {
    pub(super) implementations: Vec<usize>,
    /// A generic name includes every type argument. Share it across
    /// the receivers dropped by the same instance.
    callers: Vec<String>,
    /// Source order for editing, indexed by the consumed resource type for
    /// recursive uses. A use can precede the declaration it needs.
    rules: Vec<DropRule>,
    collections: BTreeMap<String, usize>,
}

impl DropContracts {
    pub(super) fn register(
        &mut self,
        owner: IndexedOwner,
        element: &str,
        parameters: &[String],
        at: usize,
        position: &SourcePosition,
    ) -> Result<(), ClickError> {
        let [receiver] = parameters else {
            return Err(error_at(
                position,
                "collection cleanup needs a single receiver",
            ));
        };
        if self
            .collections
            .insert(owner.instance(element), self.rules.len())
            .is_some()
        {
            return Err(error_at(position, "duplicate collection cleanup contract"));
        }
        let mut caller = crate::languages::rust::names::qualified_name(owner.cleanup.split("::"));
        crate::languages::rust::names::push_type_argument(&mut caller, element);
        self.rules.push(DropRule {
            kind: Receiver::Collection {
                owner,
                element: element.to_owned(),
            },
            caller: self.callers.len(),
            at,
            receiver: receiver.clone(),
        });
        self.callers.push(caller);
        Ok(())
    }

    pub(super) fn register_inputs(
        &mut self,
        caller: String,
        inputs: &BTreeMap<usize, String>,
        parameters: &[String],
        at: usize,
        position: &SourcePosition,
    ) -> Result<(), ClickError> {
        crate::instrumentation::record_deterministic_work(caller.len() + inputs.len());
        for (&slot, ty) in inputs {
            let receiver = parameters
                .get(slot)
                .ok_or_else(|| error_at(position, "missing generic destructor argument"))?;
            self.rules.push(DropRule {
                kind: Receiver::Input { ty: ty.clone() },
                caller: self.callers.len(),
                at,
                receiver: receiver.clone(),
            });
        }
        self.callers.push(caller);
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
                drops: &self,
                outer: rule,
                effects: &mut effects,
                indices: Vec::new(),
                enums,
                methods: &methods,
                position,
            };
            let mut guard = Vec::new();
            let value = [(Token::Ident(rule.receiver.clone()), position.clone())];
            let subject = match &rule.kind {
                Receiver::Collection { element, .. } => {
                    guards.write_collection(id, &value, 0, &mut guard)?;
                    element
                }
                Receiver::Input { ty } => {
                    guards.write(id, ty, &value, 0, &mut guard)?;
                    ty
                }
            };
            if effects[id].callbacks.is_empty() {
                return Err(error_at(
                    position,
                    format!(
                        "no consuming destructor in `{}`",
                        display_rust_names(subject)
                    ),
                ));
            }
            if !guard.is_empty() {
                edits.push((rule.at, guard));
            }
        }
        let mut direct = vec![Vec::new(); self.callers.len()];
        for (rule, effect) in self.rules.into_iter().zip(effects) {
            direct[rule.caller].extend(effect.callbacks);
        }
        for (caller, edges) in self.callers.into_iter().zip(direct) {
            callbacks.entry(caller).or_default().extend(edges);
        }

        let mut output = Vec::with_capacity(source.len());
        let mut moved = BTreeSet::new();
        let mut tokens = source.into_iter();
        let mut cursor = 0;
        for (at, guard) in edits {
            moved.extend(
                written
                    .range(cursor..at)
                    .map(|i| output.len() + (i - cursor)),
            );
            output.extend(tokens.by_ref().take(at - cursor));
            let position = guard[0].1.clone();
            output.push((Token::Ident("requires".into()), position.clone()));
            output.extend(guard);
            output.push((Token::Semicolon, position));
            cursor = at;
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
    outer: &'a DropRule,
    indices: Vec<Spanned>,
    enums: &'a EnumInstances,
    methods: &'a BTreeMap<String, ConsumingMethod<'a>>,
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
                .insert(self.drops.callers[self.drops.rules[id].caller].clone());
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
            method.project(owner, value, position, out)?;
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
        // Quantifying over usize is valid even above an inactive arm.
        let name = &self.indices[id];
        out.extend([
            token(Token::Ident("forall".into())),
            token(Token::LParen),
            name.clone(),
            token(Token::Colon),
            token(Token::Ident("usize".into())),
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
        let Receiver::Collection { owner, element } = &self.drops.rules[id].kind else {
            unreachable!("only collection rules have indexed elements")
        };
        let token = |t| (t, self.position.clone());
        let count = self.indices.len();
        let mut name = if count == 0 {
            "i".to_owned()
        } else {
            format!("element_index{}", count - 1)
        };
        if name == self.outer.receiver {
            name.push('_');
        }
        let index = token(Token::Ident(name));
        self.indices.push(index.clone());
        let start = out.len();
        // Directly nested collections keep each quantifier beside its
        // bound. Inside a Boolean arm only the implication goes here.
        if depth == 0 {
            self.open_index(count, out);
        } else {
            out.push(token(Token::LParen));
        }
        out.push(index.clone());
        out.push(token(Token::LessThan));
        let projection = |path: &str, out: &mut Vec<Spanned>| {
            // Library paths have already been resolved by the parser.
            // Keep this declaration's qualified identity as one token.
            out.push(token(Token::Ident(path.to_owned())));
            out.push(token(Token::LParen));
            crate::instrumentation::record_deterministic_work(value.len());
            out.extend_from_slice(value);
        };
        projection(owner.length, out);
        out.push(token(Token::RParen));
        out.push(token(Token::Ident("implies".into())));
        let mut item = Vec::new();
        projection(owner.element, &mut item);
        item.extend([token(Token::Comma), index, token(Token::RParen)]);
        let before = out.len();
        self.write(id, element, &item, depth, out)?;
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
) -> Option<(String, ConsumingMethod<'_>)> {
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
    Some((
        name,
        ConsumingMethod {
            contract,
            guards: OnceCell::new(),
        },
    ))
}

/// Check the consuming method on first use. A nested value may reach
/// the same method through many distinct projections. Only substitution
/// of the receiver should be repeated for each such projection.
struct ConsumingMethod<'a> {
    contract: Cow<'a, [Spanned]>,
    guards: OnceCell<Result<Vec<Guard>, ClickError>>,
}

enum Guard {
    Never(SourcePosition),
    Variant {
        equal: bool,
        at: SourcePosition,
        constructor: Box<[Spanned]>,
    },
}

impl ConsumingMethod<'_> {
    fn project(
        &self,
        owner: &str,
        value: &[Spanned],
        position: &SourcePosition,
        out: &mut Vec<Spanned>,
    ) -> Result<(), ClickError> {
        let guards = self
            .guards
            .get_or_init(|| value_guard(&self.contract, owner, position))
            .as_ref()
            .map_err(Clone::clone)?;
        let start = out.len();
        for guard in guards {
            if start != out.len() {
                out.push((Token::Ident("and".into()), position.clone()));
            }
            match guard {
                Guard::Never(at) => out.push((Token::Ident("false".into()), at.clone())),
                Guard::Variant {
                    equal,
                    at,
                    constructor,
                } => {
                    out.push((Token::LParen, position.clone()));
                    out.extend_from_slice(value);
                    let test = if *equal {
                        Token::EqualEqual
                    } else {
                        Token::BangEqual
                    };
                    out.push((test, at.clone()));
                    out.extend_from_slice(constructor);
                    out.push((Token::RParen, position.clone()));
                }
            }
        }
        crate::instrumentation::record_deterministic_work(out.len() - start);
        Ok(())
    }
}

/// A drop supplies exactly the selected owner's resource. Each
/// additional requirement must depend on the value alone. Restrict the
/// grammar so instantiation can neither read a caller's memory nor capture
/// a free name under a quantifier.
fn value_guard(
    method: &[Spanned],
    owner: &str,
    position: &SourcePosition,
) -> Result<Vec<Guard>, ClickError> {
    let refuse = || {
        error_at(
            method.first().map_or(position, |t| &t.1),
            "consuming cleanup requires `fn drop_glue(self)` with only value preconditions and optional `ensures true`",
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
        let guard = &clause[1..];
        match guard {
            [(Token::Ident(word), at)] if word == "false" => {
                result.push(Guard::Never(at.clone()));
            }
            [
                (Token::Ident(x), _),
                (test @ (Token::EqualEqual | Token::BangEqual), at),
                constructor @ ..,
            ] if x == "self" => {
                // A fieldless variant accepts both Pending and Pending().
                let variant = match constructor {
                    [path @ .., (Token::LParen, _), (Token::RParen, _)] => path,
                    path => path,
                };
                let [path @ .., (Token::ColonColon, _), (Token::Ident(_), _)] = variant else {
                    return Err(refuse());
                };
                if signature_type(path).as_deref() != Some(owner) {
                    return Err(refuse());
                }
                result.push(Guard::Variant {
                    equal: *test == Token::EqualEqual,
                    at: at.clone(),
                    constructor: constructor.into(),
                });
            }
            _ => return Err(refuse()),
        }
    }
    Ok(result)
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/parser/rust_drop_contracts.rs");
}
