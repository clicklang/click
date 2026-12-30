//! Instantiate the domain of Rust's consuming operation. At a type
//! parameter it is an opaque predicate member. At a known type the selected
//! destructor's *contract* supplies the requirements and call edges.
//! Neither the MIR nor the proof of a callee is an input to specialization.

mod projection;
use projection::Projection;

use super::contract_bindings::{Binding, Syntax, bind_with_locals};
use super::rust_generic_functions::instance_contract;
use super::rust_trait_objects::{Spanned, error_at, is_ident, matching, split_clauses};
use super::rust_type_resources::{Ownership, ValueShape, type_at, variant_pattern};
use super::*;
use crate::instrumentation::record_deterministic_work as work;
use crate::languages::interface::RecordLayout;
use crate::languages::rust::{
    EnumInstances,
    names::{RustDestructor, display_rust_names},
    schema, standard_library,
};
use std::borrow::Cow;
use std::cell::{Cell, OnceCell};
use std::ops::Range;

use super::program_predicates::Member;

pub(super) fn consuming_predicate() -> Result<Member<'static>, ClickError> {
    let (module, name) = standard_library::precondition_predicate("Destruct::drop_glue")
        .ok_or_else(|| ClickError::new("missing precondition binding for Rust drop glue"))?;
    Member::library(module, name)
}

#[derive(Clone, Copy)]
pub(super) struct DropTypes<'a> {
    pub member: Member<'a>,
    pub destructors: &'a crate::languages::rust::Destructors,
    pub records: &'a BTreeMap<String, RecordLayout>,
    pub copy: &'a BTreeSet<String>,
}

#[cfg(test)]
impl Default for DropTypes<'_> {
    fn default() -> Self {
        static EMPTY: crate::languages::rust::Destructors = crate::languages::rust::Destructors {
            records: BTreeSet::new(),
            contract_methods: BTreeSet::new(),
        };
        static RECORDS: BTreeMap<String, RecordLayout> = BTreeMap::new();
        Self {
            member: consuming_predicate().unwrap(),
            destructors: &EMPTY,
            records: &RECORDS,
            copy: &EMPTY.records,
        }
    }
}

struct Instance {
    name: String,
    tokens: Range<usize>,
    owner: Option<(String, String)>,
}

/// Keep a logical declaration in a Rust sidecar under its own Click
/// binders. Only program contracts have nominal Rust receivers.
enum Region {
    Logical(Range<usize>),
    Instance(Instance),
}

#[derive(Default)]
pub(super) struct DropContracts {
    pub(super) implementations: Vec<usize>,
    regions: Vec<Region>,
}

impl DropContracts {
    pub(super) fn logical(&mut self, tokens: Range<usize>) {
        self.regions.push(Region::Logical(tokens));
    }

    pub(super) fn instance(
        &mut self,
        name: String,
        generic: &str,
        arguments: &[String],
        parameters: &[String],
        tokens: Range<usize>,
    ) -> Result<(), ClickError> {
        let owner = if let Some(model) = standard_library::cleanup_owner(generic) {
            let ([element], [receiver]) = (arguments, parameters) else {
                return Err(ClickError::new(
                    "collection cleanup needs one element type and one receiver",
                ));
            };
            Some((model.instance(element), receiver.clone()))
        } else {
            None
        };
        self.regions.push(Region::Instance(Instance {
            name,
            tokens,
            owner,
        }));
        Ok(())
    }

    pub(super) fn method(&mut self, target: &str, tokens: Range<usize>) {
        self.regions.push(Region::Instance(Instance {
            name: target.to_owned(),
            tokens,
            owner: None,
        }));
    }

    pub(super) fn specialize(
        self,
        source: Vec<Spanned>,
        written: BTreeSet<usize>,
        enums: &EnumInstances,
        types: DropTypes<'_>,
        callbacks: &mut InterfaceCallbacks,
    ) -> Result<(Vec<Spanned>, BTreeSet<usize>), ClickError> {
        let member = types.member;
        if !member.used_in(&source) {
            return Ok((source, written));
        }
        let mut methods = BTreeMap::new();
        for &at in &self.implementations {
            work(1);
            if let Some((owner, method)) = destructor(&source, at, written.contains(&at))
                && methods.insert(owner, method).is_some()
            {
                return Err(error_at(&source[at].1, "duplicate Destruct contract"));
            }
        }
        for region in &self.regions {
            let Region::Instance(instance) = region else {
                continue;
            };
            work(1);
            if let Some((ty, parameter)) = &instance.owner {
                let declaration = &source[instance.tokens.clone()];
                let start = declaration
                    .iter()
                    .position(|s| s.0 == Token::LBrace)
                    .ok_or_else(|| error_at(&declaration[0].1, "missing consuming contract"))?;
                let method = ConsumingMethod {
                    name: instance.name.clone(),
                    receiver: parameter.clone(),
                    contract: Cow::Borrowed(&declaration[start..]),
                    requirements: OnceCell::new(),
                    unconditional: Cell::new(false),
                };
                if methods.insert(ty.clone(), method).is_some() {
                    return Err(error_at(&declaration[0].1, "duplicate consuming contract"));
                }
            }
        }
        let operations = Operations {
            member,
            methods,
            ownership: Ownership::new(&source, types.records, enums, types.copy.clone()),
            destructors: types.destructors,
        };
        // A signature can make a library method available without calling
        // it. Read the roots first. Reading a requirement follows precisely
        // its selected methods, including nested ones, by receiver type.
        let mut edits = Vec::new();
        let mut deferred = Vec::new();
        let mut start = 0;
        for region in &self.regions {
            let tokens = match region {
                Region::Instance(instance) => &instance.tokens,
                Region::Logical(tokens) => tokens,
            };
            operations.expand(&source, start..tokens.start, None, callbacks, &mut edits)?;
            start = tokens.end;
            let Region::Instance(instance) = region else {
                continue;
            };
            if let Some((owner, _)) = &instance.owner
                && types.destructors.contract_methods.contains(&instance.name)
            {
                deferred.push((owner, instance));
            } else {
                operations.expand(
                    &source,
                    instance.tokens.clone(),
                    Some(&instance.name),
                    callbacks,
                    &mut edits,
                )?;
            }
        }
        operations.expand(&source, start..source.len(), None, callbacks, &mut edits)?;
        for (owner, instance) in deferred {
            if operations.methods[owner].requirements.get().is_some() {
                operations.expand(
                    &source,
                    instance.tokens.clone(),
                    Some(&instance.name),
                    callbacks,
                    &mut edits,
                )?;
            } else {
                edits.push((instance.tokens.clone(), Vec::new()));
            }
        }
        if edits.is_empty() {
            return Ok((source, written));
        }
        edits.sort_unstable_by_key(|edit| edit.0.start);
        // Complete the reads first, then move the tokens and transport
        // the instance positions produced by the generic pass.
        let mut output = Vec::with_capacity(source.len());
        let mut moved = BTreeSet::new();
        let mut tokens = source.into_iter();
        let mut cursor = 0;
        for (range, guard) in edits {
            moved.extend(
                written
                    .range(cursor..range.start)
                    .map(|i| output.len() + (i - cursor)),
            );
            output.extend(tokens.by_ref().take(range.start - cursor));
            output.extend(guard);
            tokens.by_ref().take(range.len()).for_each(drop);
            cursor = range.end;
        }
        moved.extend(written.range(cursor..).map(|i| output.len() + (i - cursor)));
        output.extend(tokens);
        Ok((output, moved))
    }
}

/// A complete `forall (x: T) { ... }` with this one body expression.
fn enclosing_universal(source: &[Spanned], body: &Range<usize>) -> Option<Range<usize>> {
    use Token::*;
    if body.start < 7
        || !matches!(source.get(body.end), Some((RBrace, _)))
        || source[body.start - 1].0 != LBrace
        || source[body.start - 2].0 != RParen
    {
        return None;
    }
    let mut start = body.start - 3;
    while matches!(
        source[start].0,
        Ident(_) | LessThan | GreaterThan | ShiftRight | ColonColon | Comma
    ) {
        start = start.checked_sub(1)?;
    }
    let head = start.checked_sub(3)?;
    matches!(&source[head..=start], [(Ident(word),_), (LParen,_), (Ident(_),_), (Colon,_)] if word == "forall")
        .then_some(head..body.end + 1)
}

struct ConsumingMethod<'a> {
    name: String,
    receiver: String,
    contract: Cow<'a, [Spanned]>,
    requirements: OnceCell<Result<Vec<Requirement>, ClickError>>,
    // Other instantiations can reuse the answer without rewalking a
    // shared tree of unconditional methods. Keep each direct edge.
    unconditional: Cell<bool>,
}

fn destructor(
    source: &[Spanned],
    at: usize,
    instance: bool,
) -> Option<(String, ConsumingMethod<'_>)> {
    let implementation = super::rust_type_resources::impl_receiver(source, at)?;
    let method_name = implementation.destructor?;
    let RustDestructor::Glue(_) = &method_name else {
        return None;
    };
    let start = implementation.path.end + 1;
    let external = instance && is_ident(source.get(start), "extern");
    let method = source.get(start + usize::from(external)..)?;
    // Address-taking destructors can require separate memory. An owned
    // value supplies only its own resource and the stated value facts.
    if !matches!(method, [(Token::Ident(f), _), (Token::Ident(name), _), (Token::LParen, _),
        (Token::Ident(receiver), _), (Token::RParen, _), (Token::LBrace, _), ..]
        if f == "fn" && name == "drop_glue" && receiver == "self")
    {
        return None;
    }
    let contract = instance_contract(&method[5..=matching(method, 5)?]);
    Some((
        implementation.name,
        ConsumingMethod {
            name: method_name.contract_name(),
            receiver: "self".into(),
            contract,
            requirements: OnceCell::new(),
            unconditional: Cell::new(false),
        },
    ))
}

/// A method's pure prerequisites can be used under many different
/// projections. Resolve receiver occurrences and quantifier slots once.
struct Requirement {
    variables: Vec<Vec<Spanned>>,
    locals: usize,
    body: Vec<Spanned>,
    bindings: Vec<Binding>,
}

impl ConsumingMethod<'_> {
    fn read(&self, ty: &str) -> Result<Vec<Requirement>, ClickError> {
        use Token::*;
        let mut requirements = Vec::new();
        let mut consumed = false;
        let end = self.contract.len() - 1;
        work(end);
        for clause in split_clauses(&self.contract[1..end]) {
            // The receiver transfers implicitly unless it was stated.
            // Its postconditions are local to the consuming call.
            if is_ident(clause.first(), "ensures") {
                continue;
            }
            if is_ident(clause.first(), "consumes") && !consumed {
                let mut at = 1;
                if type_at(&clause, &mut at, &mut 0).as_deref() == Some(ty)
                    && matches!(&clause[at..], [(LParen,_),(Ident(receiver),_),(RParen,_)] if *receiver == self.receiver)
                {
                    consumed = true;
                    continue;
                }
            }
            if !is_ident(clause.first(), "requires") {
                return Err(error_at(
                    &clause[0].1,
                    "consuming cleanup requires a by-value receiver with only value preconditions and its own type resource; extra memory needs an explicit contract",
                ));
            }
            let mut names = vec![Some(self.receiver.clone())];
            let mut variables = Vec::new();
            let mut body = &clause[1..];
            // A fact label belongs to its definition. The caller only
            // receives the proposition it labels.
            if let [(Ident(_), _), (Colon, _), rest @ ..] = body {
                body = rest;
            }
            // A match arm is a Boolean value. A leading universal in a
            // selected method must be scoped outside the enclosing match.
            while let [
                (Ident(head), _),
                (LParen, _),
                (Ident(name), _),
                (Colon, _),
                ..,
            ] = body
                && head == "forall"
                && let Some(close) = matching(body, 1)
                && matches!(body.get(close + 1), Some((LBrace, _)))
                && matching(body, close + 1) == Some(body.len() - 1)
            {
                names.push(Some(name.clone()));
                variables.push(body[4..close].to_vec());
                body = &body[close + 2..body.len() - 1];
            }
            if body.len() == 1 && is_ident(body.first(), "true") {
                continue;
            }
            let mut locals = BTreeMap::new();
            let bindings = bind_with_locals(body, &[], &names, Syntax::Rust, |name| {
                if name == "_" {
                    return Binding::Local;
                }
                let next = names.len() + locals.len();
                Binding::Value(*locals.entry(name).or_insert(next))
            });
            requirements.push(Requirement {
                variables,
                locals: locals.len(),
                body: body.to_vec(),
                bindings,
            });
        }
        Ok(requirements)
    }
}

struct Operations<'a> {
    member: Member<'a>,
    methods: BTreeMap<String, ConsumingMethod<'a>>,
    ownership: Ownership<'a>,
    destructors: &'a crate::languages::rust::Destructors,
}

impl Operations<'_> {
    fn expand(
        &self,
        source: &[Spanned],
        range: Range<usize>,
        caller: Option<&String>,
        callbacks: &mut InterfaceCallbacks,
        edits: &mut Vec<(Range<usize>, Vec<Spanned>)>,
    ) -> Result<(), ClickError> {
        let mut edges = BTreeSet::new();
        for call in self.member.applications(source, range, type_at) {
            let call = call?;
            let mut projection = Projection::new(&source[call.start].1, call.value);
            let mut guard = Vec::new();
            self.write(
                &call.ty,
                call.value,
                &mut projection,
                &mut edges,
                &mut guard,
            )?;
            let mut replace = call.start..call.end;
            if guard.is_empty() {
                guard.push(projection.word("true"));
                // A concrete receiver may leave no condition. A universal
                // around just this predicate then has no free value to bind.
                // In particular its former parameter may now be a record.
                while let Some(outer) = enclosing_universal(source, &replace) {
                    replace = outer;
                }
            }
            edits.push((replace, guard));
        }
        if let Some(caller) = caller
            && !edges.is_empty()
        {
            callbacks.entry(caller.clone()).or_default().extend(edges);
        }
        Ok(())
    }
}

#[cfg(test)]
pub(super) fn qualify_calls(
    tokens: Vec<Token>,
    positions: Vec<SourcePosition>,
) -> (Vec<Token>, Vec<SourcePosition>) {
    let member = consuming_predicate().unwrap();
    bound_items::qualify(tokens, positions, |owner| owner == member.owner())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::languages::interface::InterfaceType;

    #[test]
    fn a_source_operation_implements_the_registered_predicate() {
        let library = parser::parse("bound Release<A> { predicate permitted(item: A); }").unwrap();
        let member = Member::resolve(&library, "test.click", "Release::permitted").unwrap();
        let (tokens, positions) = tokenizer::tokenize(
            "impl Destruct for Flag {
                fn drop_glue(self) { requires self != Flag::Pending; }
            }
            fn release(x: Flag) { requires Release::permitted<Flag>(x); }",
            None,
        )
        .unwrap();
        let (tokens, positions) =
            bound_items::qualify(tokens, positions, |owner| owner == member.owner());
        let source = tokens.into_iter().zip(positions).collect::<Vec<_>>();
        let drops = DropContracts {
            implementations: vec![0],
            ..Default::default()
        };
        let (output, _) = drops
            .specialize(
                source,
                BTreeSet::new(),
                &EnumInstances::new(),
                DropTypes {
                    member,
                    ..Default::default()
                },
                &mut InterfaceCallbacks::new(),
            )
            .unwrap();
        assert_eq!(
            output
                .iter()
                .filter(|s| is_ident(Some(s), "Pending"))
                .count(),
            2
        );
        assert!(
            !output
                .iter()
                .any(|s| is_ident(Some(s), "Release::permitted"))
        );
    }

    #[test]
    fn a_record_contributes_one_grouped_predicate() {
        let (tokens, positions) = tokenizer::tokenize(
            "impl Destruct for Flag {
                fn drop_glue(self) { requires self != Flag::Pending; }
            }
            fn f(x: Pair) { requires not Destruct::ready<Pair>(x); }",
            None,
        )
        .unwrap();
        let (tokens, positions) = rust_drop_contracts::qualify_calls(tokens, positions);
        let source = tokens.into_iter().zip(positions).collect::<Vec<_>>();
        let flag = InterfaceType::Parameter(crate::kernel::TypeParameterName::intern("Flag"));
        for (ty, field) in [("Flag", flag), ("u32", InterfaceType::UInt32)] {
            let width = field.to_kernel_type().byte_width();
            let layout = RecordLayout::from_explicit_fields(
                vec![
                    ("left".into(), field, 0, width),
                    ("right".into(), field, width, width),
                ],
                2 * width,
                width,
            )
            .unwrap()
            .with_test_rust_field_type("left", ty.into())
            .with_test_rust_field_type("right", ty.into());
            let drops = DropContracts {
                implementations: vec![0],
                ..Default::default()
            };
            let (output, _) = drops
                .specialize(
                    source.clone(),
                    BTreeSet::new(),
                    &EnumInstances::new(),
                    DropTypes {
                        records: &BTreeMap::from([("Pair".to_string(), layout)]),
                        ..Default::default()
                    },
                    &mut InterfaceCallbacks::new(),
                )
                .unwrap();
            let after_not = output
                .iter()
                .position(|s| is_ident(Some(s), "not"))
                .unwrap()
                + 1;
            if field == flag {
                let close = matching(&output, after_not).unwrap();
                assert_eq!(output[close + 1].0, Token::Semicolon);
                assert_eq!(
                    output[after_not..close]
                        .iter()
                        .filter(|s| is_ident(Some(s), "Pending"))
                        .count(),
                    2
                );
            } else {
                assert!(is_ident(output.get(after_not), "true"));
            }
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/parser/rust_drop_contracts.rs");
}
