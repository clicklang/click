//! Instantiate the domain of Rust's consuming operation. At a type
//! parameter it is an opaque predicate member. At a known type the selected
//! destructor's *contract* supplies the requirements and call edges.
//! Neither the MIR nor the proof of a callee is an input to specialization.

mod projection;
use super::program_predicates::Selections;
use super::rust_trait_objects::{Spanned, error_at, is_ident};
use super::rust_type_resources::{Ownership, ValueShape, type_at};
use super::*;
use crate::instrumentation::record_deterministic_work as work;
use crate::languages::interface::RecordLayout;
use crate::languages::rust::{
    EnumInstances,
    names::{RustDestructor, display_rust_names},
    standard_library,
};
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
            records: BTreeMap::new(),
            contract_methods: BTreeSet::new(),
        };
        static RECORDS: BTreeMap<String, RecordLayout> = BTreeMap::new();
        static COPY: BTreeSet<String> = BTreeSet::new();
        Self {
            member: consuming_predicate().unwrap(),
            destructors: &EMPTY,
            records: &RECORDS,
            copy: &COPY,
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
        mut source: Vec<Spanned>,
        written: BTreeSet<usize>,
        enums: &EnumInstances,
        types: DropTypes<'_>,
        callbacks: &mut InterfaceCallbacks,
    ) -> Result<(Vec<Spanned>, BTreeSet<usize>, Selections), ClickError> {
        let member = types.member;
        if !member.used_in(&source) {
            return Ok((source, written, Selections::default()));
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
                let method = ConsumingMethod {
                    name: instance.name.clone(),
                    receiver: parameter.clone(),
                };
                if methods.insert(ty.clone(), method).is_some() {
                    return Err(error_at(
                        &source[instance.tokens.start].1,
                        "duplicate consuming contract",
                    ));
                }
            }
        }
        let mut operations = Operations {
            member,
            methods,
            ownership: Ownership::new(&source, types.records, enums, types.copy.clone()),
            destructors: types.destructors,
            selections: Selections {
                member: member.name().into(),
                ..Selections::default()
            },
            requested: Vec::new(),
            direct: BTreeMap::new(),
        };
        // A library signature can make a contract available without
        // calling it. Follow only selected receivers and their own calls.
        let mut edits = Vec::new();
        let mut deferred = BTreeMap::new();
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
            if instance.owner.is_some()
                && types.destructors.contract_methods.contains(&instance.name)
            {
                deferred.insert(&instance.name, instance);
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
        while let Some(method) = operations.requested.pop() {
            if let Some(instance) = deferred.remove(&method) {
                operations.expand(
                    &source,
                    instance.tokens.clone(),
                    Some(&instance.name),
                    callbacks,
                    &mut edits,
                )?;
            }
        }
        // Only the member's identity changes. Its receiver, lexical
        // bindings, source locations and instance offsets all stay intact.
        for (at, id) in edits {
            source[at].0 = Token::Ident(id);
        }
        if deferred.is_empty() {
            return Ok((source, written, operations.selections));
        }
        // Omit unused library contracts and transport the instantiation
        // offsets past the omitted ranges.
        let mut unused = deferred
            .into_values()
            .map(|instance| instance.tokens.clone())
            .collect::<Vec<_>>();
        unused.sort_unstable_by_key(|r| r.start);
        let mut output = Vec::with_capacity(source.len());
        let mut moved = BTreeSet::new();
        let mut tokens = source.into_iter();
        let mut cursor = 0;
        for range in unused {
            moved.extend(
                written
                    .range(cursor..range.start)
                    .map(|i| output.len() + (i - cursor)),
            );
            output.extend(tokens.by_ref().take(range.start - cursor));
            tokens.by_ref().take(range.len()).for_each(drop);
            cursor = range.end;
        }
        moved.extend(written.range(cursor..).map(|i| output.len() + (i - cursor)));
        output.extend(tokens);
        Ok((output, moved, operations.selections))
    }
}

struct ConsumingMethod {
    name: String,
    receiver: String,
}

fn destructor(source: &[Spanned], at: usize, instance: bool) -> Option<(String, ConsumingMethod)> {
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
    Some((
        implementation.name,
        ConsumingMethod {
            name: method_name.contract_name(),
            receiver: "self".into(),
        },
    ))
}

struct Operations<'a> {
    member: Member<'a>,
    methods: BTreeMap<String, ConsumingMethod>,
    ownership: Ownership<'a>,
    destructors: &'a crate::languages::rust::Destructors,
    selections: Selections,
    requested: Vec<String>,
    direct: BTreeMap<String, BTreeSet<String>>,
}

impl Operations<'_> {
    fn expand(
        &mut self,
        source: &[Spanned],
        range: Range<usize>,
        caller: Option<&String>,
        callbacks: &mut InterfaceCallbacks,
        edits: &mut Vec<(usize, String)>,
    ) -> Result<(), ClickError> {
        let mut edges = BTreeSet::new();
        for call in self.member.applications(source, range, type_at) {
            let call = call?;
            // The parser already knows the type and scope of a forwarded
            // parameter. Keep the ordinary member call in that case.
            if !self.methods.contains_key(&call.ty)
                && matches!(
                    self.ownership.shape(&call.ty, false),
                    Some(ValueShape::Parameter)
                )
            {
                continue;
            }
            let position = &source[call.start].1;
            let id = self.select(&call.ty, position, &mut edges)?;
            edits.push((call.start, id));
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
        let (output, _, selections) = drops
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
            1
        );
        assert!(
            matches!(selections.nodes.values().next(),Some(program_predicates::Selection::Contract {operation,..}) if operation.contains("Flag"))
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
            let (output, _, selections) = drops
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
            let Token::Ident(id) = &output[after_not].0 else {
                panic!("one predicate call")
            };
            // Keep <Pair>(x) even for a guard without prerequisites. Both
            // selections still need to check the written argument.
            assert!(is_ident(output.get(after_not + 2), "Pair"));
            assert!(is_ident(output.get(after_not + 5), "x"));
            assert_eq!(output[after_not + 7].0, Token::Semicolon);
            if field == flag {
                let Some(program_predicates::Selection::Fields { fields, .. }) =
                    selections.nodes.get(id)
                else {
                    panic!("record projection")
                };
                assert_eq!(
                    fields.iter().map(|f| f.0.as_str()).collect::<Vec<_>>(),
                    ["left", "right"]
                );
                assert_eq!(fields[0].1, fields[1].1);
            } else {
                assert!(matches!(
                    selections.nodes[id],
                    program_predicates::Selection::Trivial
                ));
            }
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/parser/rust_drop_contracts.rs");
}
