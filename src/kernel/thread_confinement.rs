//! Definition-level restrictions on direct worker transfer.
//!
//! An authority control owns a population authority, and moving the control
//! alone does not transfer the authority's borrows or mutex custody. Until a
//! synchronization protocol owns it, the control stays in its creating
//! thread. Only the parent may collect a completion. Wrapping either resource
//! preserves its confinement. Compute this property when installing definitions
//! so that worker handoff only needs to read it.

use std::collections::{BTreeMap, VecDeque};

use super::{CompositeResourceDefinition, Resource, ResourceFact};

pub(super) fn propagate_thread_confinement(definitions: &mut [CompositeResourceDefinition]) {
    for definition in definitions.iter_mut() {
        let ingredients = definition.contains.iter().chain(
            definition
                .matched
                .iter()
                .flat_map(|body| body.arms.iter())
                .flat_map(|arm| arm.contains.iter()),
        );
        definition.contains_mutex_authority = false;
        for spec in ingredients {
            match spec.family() {
                super::ResourceFamily::MutexGuard
                | super::ResourceFamily::MutexLive
                | super::ResourceFamily::MutexUse => definition.contains_mutex_authority = true,
                super::ResourceFamily::Completion => definition.thread_confined = true,
                _ => {}
            }
        }
        definition.thread_confined |= definition.contains_mutex_authority;
    }
    let dependents = definition_dependents(definitions);
    propagate_population_reach_with(definitions, &dependents);
    propagate_nested_views(definitions);
    let mut pending: VecDeque<_> = definitions
        .iter()
        .enumerate()
        .filter_map(|(index, definition)| definition.thread_confined.then_some(index))
        .collect();
    while let Some(child) = pending.pop_front() {
        for &parent in &dependents[child] {
            if !definitions[parent].thread_confined
                || (definitions[child].contains_mutex_authority
                    && !definitions[parent].contains_mutex_authority)
            {
                definitions[parent].thread_confined = true;
                definitions[parent].contains_mutex_authority |=
                    definitions[child].contains_mutex_authority;
                pending.push_back(parent);
            }
        }
    }
}

/// Marks each definition that owns a resource with a `views` in its body, at
/// any depth. A `views` of a resource is a view of the marked body itself, so
/// it starts the search but does not extend it.
fn propagate_nested_views(definitions: &mut [CompositeResourceDefinition]) {
    let owners = definition_dependents_through(definitions, |spec| !spec.is_view());
    let mut pending: VecDeque<_> = definitions
        .iter()
        .enumerate()
        .filter_map(|(index, definition)| {
            let arms = definition.matched.iter().flat_map(|body| &body.arms);
            let mut contained = definition
                .contains
                .iter()
                .chain(arms.flat_map(|arm| &arm.contains));
            contained.any(|spec| spec.is_view()).then_some(index)
        })
        .collect();
    for &index in &pending {
        definitions[index].has_a_view = true;
    }
    while let Some(child) = pending.pop_front() {
        for &parent in &owners[child] {
            if !definitions[parent].nests_a_view {
                definitions[parent].nests_a_view = true;
                pending.push_back(parent);
            }
        }
    }
}

/// Marks what each definition reaches through its body: a population, or a
/// `views`. The surface's own definition list and the kernel-installed one
/// must agree, so both run these passes.
pub fn propagate_body_reach(definitions: &mut [CompositeResourceDefinition]) {
    let dependents = definition_dependents(definitions);
    propagate_population_reach_with(definitions, &dependents);
    propagate_nested_views(definitions);
    super::owned_footprint_reach::propagate_footprint_reads(definitions, &dependents);
}

/// Marks each definition that is authorized, holds a population authority,
/// or contains or names such a definition.
fn propagate_population_reach_with(
    definitions: &mut [CompositeResourceDefinition],
    dependents: &[Vec<usize>],
) {
    for definition in definitions.iter_mut() {
        definition.reaches_population = definition.authorized
            || definition
                .contains
                .iter()
                .chain(
                    definition
                        .matched
                        .iter()
                        .flat_map(|body| body.arms.iter())
                        .flat_map(|arm| arm.contains.iter()),
                )
                .any(|spec| matches!(spec.term(), super::ResourceTerm::PopulationAuthority { .. }));
    }
    propagate_allocation_ownership_with(definitions, dependents);
    propagate_live_parameters_with(definitions, dependents);
    let mut reaching: VecDeque<_> = definitions
        .iter()
        .enumerate()
        .filter_map(|(index, definition)| definition.reaches_population.then_some(index))
        .collect();
    while let Some(child) = reaching.pop_front() {
        for &parent in &dependents[child] {
            if !definitions[parent].reaches_population {
                definitions[parent].reaches_population = true;
                reaching.push_back(parent);
            }
        }
    }
}

/// Marks each definition whose body, in any arm, owns an allocation token,
/// contains or names a definition so marked, or owns the right to receive one
/// that is published.
fn propagate_allocation_ownership_with(
    definitions: &mut [CompositeResourceDefinition],
    dependents: &[Vec<usize>],
) {
    let mut owning = VecDeque::new();
    let mut receivers: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (index, definition) in definitions.iter_mut().enumerate() {
        let arms = definition.matched.iter().flat_map(|body| body.arms.iter());
        let owned = definition
            .contains
            .iter()
            .chain(arms.flat_map(|arm| arm.contains.iter()))
            .filter(|spec| spec.access() == super::ResourceAccessMode::Own);
        let mut owns_token = false;
        for spec in owned {
            if let super::ResourceTerm::Publication {
                side: super::PublicationSide::Subscriber,
                payload,
                ..
            } = spec.term()
                && let Some(name) = payload.resource.contained_definition_name()
            {
                receivers.entry(name.to_string()).or_default().push(index);
            }
            owns_token |= spec.family() == super::ResourceFamily::Token
                && spec.declared_name() == Some(ResourceFact::ALLOCATION_RESOURCE_NAME);
        }
        definition.may_own_allocation = owns_token;
        if owns_token {
            owning.push_back(index);
        }
    }
    while let Some(child) = owning.pop_front() {
        let receivers = receivers
            .remove(definitions[child].name())
            .unwrap_or_default();
        for &parent in dependents[child].iter().chain(&receivers) {
            if !definitions[parent].may_own_allocation {
                definitions[parent].may_own_allocation = true;
                owning.push_back(parent);
            }
        }
    }
}

/// Finds each definition's parameters that are null or live in every instance.
fn propagate_live_parameters_with(
    definitions: &mut [CompositeResourceDefinition],
    dependents: &[Vec<usize>],
) {
    let by_name: BTreeMap<String, usize> = definitions
        .iter()
        .enumerate()
        .map(|(index, definition)| (definition.name().to_owned(), index))
        .collect();
    for definition in definitions.iter_mut() {
        definition.live_parameters.clear();
    }
    let mut changed: VecDeque<_> = (0..definitions.len()).collect();
    while let Some(index) = changed.pop_front() {
        let live = live_parameters(&definitions[index], |family| {
            by_name
                .get(family)
                .map_or(&[], |index| &definitions[*index].live_parameters)
        });
        if live.len() > definitions[index].live_parameters.len() {
            definitions[index].live_parameters = live;
            changed.extend(&dependents[index]);
        }
    }
}

/// The parameters of `definition` that are null or live in every instance,
/// given those of the definitions its body owns.
fn live_parameters<'a>(
    definition: &'a CompositeResourceDefinition,
    of_family: impl Fn(&str) -> &'a [usize],
) -> Vec<usize> {
    use super::object_types::contract_requirements::zero;
    use super::{ComparisonOperator, SpecExpression, SpecProposition};
    let named = |expression: &SpecExpression| {
        let mut expression = expression;
        while let SpecExpression::Cast(inner, _) | SpecExpression::PointerCoercion(inner, _) =
            expression
        {
            expression = inner;
        }
        let SpecExpression::ProgramExpression(expression) = expression else {
            return None;
        };
        named_parameter(definition, expression)
    };
    // The parameters `fact` compares with null by `with`.
    let against_null = |fact: &SpecProposition, with: ComparisonOperator| match fact {
        SpecProposition::Comparison {
            left,
            operator,
            right,
        } if *operator == with => {
            if zero(right) {
                named(left)
            } else if zero(left) {
                named(right)
            } else {
                None
            }
        }
        _ => None,
    };
    let through_family = |family: &str, arguments: &[SpecExpression]| {
        of_family(family)
            .iter()
            .filter_map(|index| named(arguments.get(*index)?))
            .collect::<Vec<_>>()
    };
    let owned = |clause: &super::ResourceSpec| {
        if clause.access() != super::ResourceAccessMode::Own || clause.guard().is_some() {
            return Vec::new();
        }
        let term = match clause.term() {
            super::ResourceTerm::Instance { resource, .. } => resource,
            term => term,
        };
        match term {
            super::ResourceTerm::Memory(range) => {
                let ends = (literal_word(&range.start), literal_word(&range.end));
                matches!(ends, (Some(0), Some(end)) if end > 0 && range.guard.is_none())
                    .then(|| named_parameter(definition, &range.base))
                    .flatten()
                    .into_iter()
                    .collect()
            }
            super::ResourceTerm::Token {
                name, arguments, ..
            } if name == ResourceFact::ALLOCATION_RESOURCE_NAME => match arguments.as_slice() {
                [block, size] if positive(size) => named(block).into_iter().collect(),
                _ => Vec::new(),
            },
            super::ResourceTerm::Composite {
                name, arguments, ..
            } => through_family(name, arguments),
            _ => Vec::new(),
        }
    };
    let held = |clauses: &[super::ResourceSpec], children: &[super::ResourceChildSpec]| {
        clauses
            .iter()
            .flat_map(owned)
            .chain(
                children
                    .iter()
                    .flat_map(|child| through_family(&child.resource, &child.arguments)),
            )
            .collect::<std::collections::BTreeSet<_>>()
    };
    let mut live = held(&definition.contains, &definition.children);
    if let Some(matched) = &definition.matched {
        let mut arms = matched.arms.iter().map(|arm| {
            let mut live = held(&arm.contains, &arm.children);
            let null = arm
                .facts
                .iter()
                .filter_map(|fact| against_null(fact, ComparisonOperator::Equal));
            live.extend(null);
            live
        });
        let first = arms.next().unwrap_or_default();
        live.extend(arms.fold(first, |live, arm| &live & &arm));
    }
    if let Some(condition) = &definition.condition {
        // Without the body the parameter is null.
        let guarded = against_null(condition, ComparisonOperator::NotEqual);
        live.retain(|index| Some(*index) == guarded);
    }
    live.into_iter().collect()
}

/// The parameter of `definition` that `expression` names, casts aside.
fn named_parameter(
    definition: &CompositeResourceDefinition,
    expression: &super::ProgramExpression,
) -> Option<usize> {
    let mut expression = expression;
    while let super::ProgramExpression::Cast {
        expression: inner, ..
    } = expression
    {
        expression = inner;
    }
    let super::ProgramExpression::Variable(name) = expression else {
        return None;
    };
    definition.parameters.iter().position(|parameter| {
        parameter.binding_name() == name
            || matches!(name, super::BindingName::Named(name) if name == parameter.name())
    })
}

/// Whether `size` is a constant other than zero.
fn positive(size: &super::SpecExpression) -> bool {
    match size {
        super::SpecExpression::Value(value) => word(value).is_some_and(|word| word > 0),
        super::SpecExpression::ProgramExpression(size) => {
            literal_word(size).is_some_and(|word| word > 0)
        }
        super::SpecExpression::Cast(size, _) => positive(size),
        _ => false,
    }
}

/// A literal integer that is not negative.
fn literal_word(expression: &super::ProgramExpression) -> Option<u64> {
    match expression {
        super::ProgramExpression::Value(value) => word(value),
        _ => None,
    }
}

fn word(value: &super::StoredProgramValue) -> Option<u64> {
    let (_, word) = value.value().written_machine()?;
    let bits = match word.written_literal_bits() {
        Some((_, bits)) => bits,
        None => word.written_input_view().written_word32()?.into(),
    };
    i32::try_from(bits).ok()?.try_into().ok()
}

/// For each definition, the definitions that contain or name it as a child.
fn definition_dependents(definitions: &[CompositeResourceDefinition]) -> Vec<Vec<usize>> {
    definition_dependents_through(definitions, |_| true)
}

/// As [`definition_dependents`], following only the body clauses `follows`
/// accepts. Named children are always followed: each is owned.
fn definition_dependents_through(
    definitions: &[CompositeResourceDefinition],
    follows: impl Fn(&super::ResourceSpec) -> bool,
) -> Vec<Vec<usize>> {
    let by_name: BTreeMap<&str, usize> = definitions
        .iter()
        .enumerate()
        .map(|(index, definition)| (definition.name(), index))
        .collect();
    let mut dependents = vec![Vec::new(); definitions.len()];
    for (parent, definition) in definitions.iter().enumerate() {
        let contained = definition
            .contains
            .iter()
            .chain(
                definition
                    .matched
                    .iter()
                    .flat_map(|body| body.arms.iter())
                    .flat_map(|arm| arm.contains.iter()),
            )
            .filter(|spec| follows(spec))
            .filter_map(|spec| spec.contained_definition_name());
        let children = definition.children.iter().chain(
            definition
                .matched
                .iter()
                .flat_map(|body| body.arms.iter())
                .flat_map(|arm| arm.children.iter()),
        );
        for name in contained.chain(children.map(|child| child.resource.as_str())) {
            if let Some(&child) = by_name.get(name) {
                dependents[child].push(parent);
            }
        }
    }
    dependents
}

pub(super) fn confined_resource_name<'a>(
    fact: &'a ResourceFact,
    definitions: &[CompositeResourceDefinition],
) -> Option<&'a str> {
    let name = match fact {
        ResourceFact::Own(
            Resource::Footprint(_) | Resource::Parameter(_) | Resource::Emp | Resource::Star(_),
            _,
        )
        | ResourceFact::View(
            Resource::Footprint(_) | Resource::Parameter(_) | Resource::Emp | Resource::Star(_),
        ) => return None,
        // Moving the atom alone does not transfer its borrow share/hold custody.
        ResourceFact::Own(Resource::PopulationAuthority(description), _)
        | ResourceFact::View(Resource::PopulationAuthority(description)) => {
            return Some(description.family());
        }
        ResourceFact::Own(Resource::MutexUse(_), _) | ResourceFact::View(Resource::MutexUse(_)) => {
            return Some("mutex use");
        }
        ResourceFact::Own(Resource::Completion(_), _)
        | ResourceFact::View(Resource::Completion(_)) => return Some("completion"),
        ResourceFact::Own(Resource::MutexLive(_), _)
        | ResourceFact::View(Resource::MutexLive(_)) => return Some("mutex lifetime"),
        ResourceFact::Own(Resource::ConditionalMutexGuard(_), _)
        | ResourceFact::View(Resource::ConditionalMutexGuard(_)) => {
            return Some("conditional mutex guard");
        }
        ResourceFact::Own(Resource::MutexGuard(_), _)
        | ResourceFact::View(Resource::MutexGuard(_)) => return Some("mutex guard"),
        ResourceFact::Own(Resource::Composite { name, .. }, _)
        | ResourceFact::View(Resource::Composite { name, .. })
        | ResourceFact::Own(Resource::Token { name, .. }, _)
        | ResourceFact::View(Resource::Token { name, .. }) => name.as_str(),
        ResourceFact::Own(Resource::Instance(instance), _)
        | ResourceFact::View(Resource::Instance(instance)) => instance.name.as_str(),
        // A publication right is the handoff itself: a worker may hold it.
        ResourceFact::Own(
            Resource::Memory(_) | Resource::Iterated(_) | Resource::Publication(_),
            _,
        )
        | ResourceFact::View(
            Resource::Memory(_) | Resource::Iterated(_) | Resource::Publication(_),
        ) => {
            return None;
        }
    };
    definitions
        .binary_search_by(|definition| definition.name().cmp(name))
        .ok()
        .filter(|&index| definitions[index].thread_confined)
        .map(|_| name)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{ResourceAccessMode, ResourceSpec, SpecProposition};

    /// A parameter counts as live only when every instance owns a byte or the
    /// block there, or the instance is there only when it is not null.
    #[test]
    fn a_resource_shows_a_parameter_live_only_when_every_instance_owns_there() {
        use super::super::{
            ComparisonOperator, MemorySegment, ProgramExpression, ProgramParameter, ProgramType,
            SpecExpression,
        };
        let name = |name: &str| ProgramExpression::Variable(name.into());
        let int = |value| crate::kernel::program_expression::int32_literal(value);
        let block = |size| {
            ResourceSpec::token(
                ResourceAccessMode::Own,
                ResourceFact::ALLOCATION_RESOURCE_NAME.into(),
                vec![name("p"), size],
                vec![ProgramType::Void.ptr(), ProgramType::Int32],
            )
        };
        let bytes = |start, end| {
            ResourceSpec::owned_memory(MemorySegment::new(name("p"), int(start), int(end)))
        };
        let nonzero = |tested: &str| SpecProposition::Comparison {
            left: SpecExpression::ProgramExpression(name(tested)),
            operator: ComparisonOperator::NotEqual,
            right: SpecExpression::ProgramExpression(int(0)),
        };
        let mut found = Vec::new();
        for (condition, owned) in [
            (None, block(int(4))),
            (None, bytes(0, 1)),
            (Some(nonzero("p")), block(int(4))),
            (None, block(int(0))),
            (None, block(name("n"))),
            (None, bytes(0, 0)),
            (None, bytes(0, u32::MAX)),
            (None, bytes(1, 2)),
            (Some(nonzero("n")), block(int(4))),
        ] {
            let mut definitions = vec![CompositeResourceDefinition::new(
                "r",
                vec![
                    ProgramParameter::new("p", ProgramType::Void.ptr()),
                    ProgramParameter::new("n", ProgramType::Int32),
                ],
                condition,
                false,
                vec![owned],
                vec![],
            )];
            propagate_body_reach(&mut definitions);
            found.push(!definitions[0].live_parameters.is_empty());
        }
        assert_eq!(
            found,
            [true, true, true, false, false, false, false, false, false]
        );
    }

    #[test]
    fn a_bodyless_member_can_move_but_an_authority_control_is_confined() {
        let member =
            CompositeResourceDefinition::new("member", vec![], None, false, vec![], vec![])
                .with_authorized(true);
        let control = CompositeResourceDefinition::authority_control(
            "control",
            vec![],
            None,
            vec![],
            vec![SpecProposition::Predicate {
                resource_state_dependent: true,
                resource_snapshot: None,
                name: "population_invariant".into(),
                arguments: vec![],
            }],
        );
        let mut definitions = vec![member, control];
        propagate_thread_confinement(&mut definitions);
        assert!(!definitions[0].is_thread_confined());
        assert!(definitions[1].is_thread_confined());
    }

    #[test]
    fn guards_and_completions_confine_their_transitive_wrappers() {
        use crate::kernel::{
            Address, ProgramExpression, ProgramValue, ResourceQuantity, ResourceStateSource,
            ResourceTerm, ResourceTransferRole,
        };
        let guard = ResourceSpec::new(
            ResourceTerm::MutexGuard {
                mutex: Box::new(ProgramExpression::value(ProgramValue::pointer(
                    Address::null(),
                ))),
                state_source: ResourceStateSource::Current,
            },
            ResourceAccessMode::Own,
            ResourceQuantity::One,
            ResourceTransferRole::Consume,
            ResourceStateSource::Current,
        )
        .unwrap();
        let completion = ResourceSpec::new(
            ResourceTerm::Completion {
                handle: Box::new(ProgramExpression::value(ProgramValue::uint64_literal(1))),
                state_source: ResourceStateSource::Current,
            },
            ResourceAccessMode::Own,
            ResourceQuantity::One,
            ResourceTransferRole::Consume,
            ResourceStateSource::Current,
        )
        .unwrap();
        for ingredient in [guard, completion] {
            let inner = CompositeResourceDefinition::new(
                "inner",
                vec![],
                None,
                false,
                vec![ingredient],
                vec![],
            );
            let outer = CompositeResourceDefinition::new(
                "outer",
                vec![],
                None,
                false,
                vec![ResourceSpec::composite(
                    ResourceAccessMode::Own,
                    "inner".into(),
                    vec![],
                    vec![],
                )],
                vec![],
            );
            let mut definitions = vec![inner, outer];
            propagate_thread_confinement(&mut definitions);
            assert!(
                definitions
                    .iter()
                    .all(CompositeResourceDefinition::is_thread_confined)
            );
            assert_eq!(
                confined_resource_name(
                    &ResourceFact::own_composite("outer".into(), vec![]),
                    &definitions
                ),
                Some("outer")
            );
        }
    }

    #[test]
    fn containing_a_confined_resource_inherits_confinement() {
        let contained =
            ResourceSpec::composite(ResourceAccessMode::Own, "reference".into(), vec![], vec![]);
        let outer = CompositeResourceDefinition::new(
            "wrapper",
            vec![],
            None,
            false,
            vec![contained],
            vec![],
        );
        let inner = CompositeResourceDefinition::authority_control(
            "reference",
            vec![],
            None,
            vec![],
            vec![SpecProposition::Predicate {
                resource_state_dependent: true,
                resource_snapshot: None,
                name: "population_invariant".into(),
                arguments: vec![],
            }],
        );
        let mut definitions = vec![inner, outer];
        propagate_thread_confinement(&mut definitions);
        assert!(definitions[1].is_thread_confined());
        let wrapped = ResourceFact::view_composite("wrapper".into(), vec![]);
        assert_eq!(
            confined_resource_name(&wrapped, &definitions),
            Some("wrapper")
        );
    }

    #[test]
    fn a_nested_view_marks_every_owner_above_it_and_no_viewer() {
        let define = |name: &str, contains: &[(ResourceAccessMode, &str)]| {
            let contains = contains
                .iter()
                .map(|(mode, child)| {
                    ResourceSpec::composite(*mode, (*child).into(), vec![], vec![])
                })
                .collect();
            CompositeResourceDefinition::new(name, vec![], None, false, contains, vec![])
        };
        let own = ResourceAccessMode::Own;
        let view = ResourceAccessMode::View;
        let mut definitions = vec![
            define("top", &[(own, "middle")]),
            define("middle", &[(own, "borrower")]),
            define("borrower", &[(view, "plain")]),
            define(
                "recursive_borrower",
                &[(view, "plain"), (own, "recursive_borrower")],
            ),
            define("viewer", &[(view, "middle")]),
            define("recursive", &[(own, "plain"), (own, "recursive")]),
            define("plain", &[]),
        ];
        propagate_thread_confinement(&mut definitions);
        let marked = |test: fn(&CompositeResourceDefinition) -> bool| {
            definitions
                .iter()
                .filter(|definition| test(definition))
                .map(CompositeResourceDefinition::name)
                .collect::<Vec<_>>()
        };
        assert_eq!(
            marked(|definition| definition.nests_a_view),
            ["top", "middle", "recursive_borrower"]
        );
        assert_eq!(
            marked(|definition| definition.has_a_view),
            ["borrower", "recursive_borrower", "viewer"]
        );
    }
}
