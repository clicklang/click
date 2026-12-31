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
    propagate_hidden_pointers(definitions);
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

/// Marks each definition that owns a named resource whose own body hides a
/// block, or owns a definition marked here.
fn propagate_named_hidden_blocks(
    definitions: &mut [CompositeResourceDefinition],
    owners: &[Vec<usize>],
) {
    for definition in definitions.iter_mut() {
        definition.hides_its_own_block = definition.hides_a_block_of_its_own();
    }
    let hiding: std::collections::BTreeSet<String> = definitions
        .iter()
        .filter(|definition| definition.hides_its_own_block)
        .map(|definition| definition.name.clone())
        .collect();
    let mut pending = VecDeque::new();
    for (index, definition) in definitions.iter_mut().enumerate() {
        let arms = || definition.matched.iter().flat_map(|body| &body.arms);
        let children = definition
            .children
            .iter()
            .chain(arms().flat_map(|arm| &arm.children))
            .map(|child| child.resource.as_str());
        let named = definition
            .contains
            .iter()
            .chain(arms().flat_map(|arm| &arm.contains))
            .filter(|spec| matches!(spec.term(), super::ResourceTerm::Instance { .. }))
            .filter_map(|spec| spec.contained_definition_name());
        if children.chain(named).any(|name| hiding.contains(name)) {
            definition.nests_a_named_hidden_block = true;
            pending.push_back(index);
        }
    }
    while let Some(child) = pending.pop_front() {
        for &parent in &owners[child] {
            if !definitions[parent].nests_a_named_hidden_block {
                definitions[parent].nests_a_named_hidden_block = true;
                pending.push_back(parent);
            }
        }
    }
}

/// Marks each definition that binds a pointer in its body, or owns a resource
/// marked here.
fn propagate_hidden_pointers(definitions: &mut [CompositeResourceDefinition]) {
    let owners = definition_dependents_through(definitions, |spec| !spec.is_view());
    let mut pending = VecDeque::new();
    for (index, definition) in definitions.iter_mut().enumerate() {
        definition.hides_pointer = !definition.witnesses.is_empty();
        if definition.hides_pointer {
            pending.push_back(index);
        }
    }
    propagate_named_hidden_blocks(definitions, &owners);
    while let Some(child) = pending.pop_front() {
        for &parent in &owners[child] {
            if !definitions[parent].hides_pointer {
                definitions[parent].hides_pointer = true;
                pending.push_back(parent);
            }
        }
    }
    // A body's clauses say it too, so that two of its children which hide a
    // pointer stay two resources when the body is opened.
    let hiding: std::collections::BTreeSet<String> = definitions
        .iter()
        .filter(|definition| definition.hides_pointer)
        .map(|definition| definition.name.clone())
        .collect();
    for definition in definitions {
        let arms = definition
            .matched
            .iter_mut()
            .flat_map(|body| &mut body.arms);
        let clauses = definition
            .contains
            .iter_mut()
            .chain(arms.flat_map(|arm| &mut arm.contains));
        for clause in clauses {
            clause.hides_pointer = clause
                .declared_name()
                .is_some_and(|name| hiding.contains(name));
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
    propagate_hidden_pointers(definitions);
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
    propagate_unwritten_bytes_with(definitions, dependents);
    propagate_padding_with(definitions, dependents);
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

/// Marks each definition whose body, in any arm, has an `uninitialized(...)`
/// clause, or contains or names a definition so marked, and all of them where
/// one is.
fn propagate_unwritten_bytes_with(
    definitions: &mut [CompositeResourceDefinition],
    dependents: &[Vec<usize>],
) {
    let mut holding = VecDeque::new();
    for (index, definition) in definitions.iter_mut().enumerate() {
        definition.may_hold_unwritten = super::functions::holds_unwritten_clause(definition);
        if definition.may_hold_unwritten {
            holding.push_back(index);
        }
    }
    while let Some(child) = holding.pop_front() {
        for &parent in &dependents[child] {
            if !definitions[parent].may_hold_unwritten {
                definitions[parent].may_hold_unwritten = true;
                holding.push_back(parent);
            }
        }
    }
    let beside_unwritten = definitions
        .iter()
        .any(|definition| definition.may_hold_unwritten);
    for definition in definitions {
        definition.beside_unwritten = beside_unwritten;
    }
}

/// Marks each definition whose body, in any arm, has a plain clause over
/// structs with padding, or contains or names a definition so marked.
fn propagate_padding_with(
    definitions: &mut [CompositeResourceDefinition],
    dependents: &[Vec<usize>],
) {
    let mut leaving = VecDeque::new();
    for (index, definition) in definitions.iter_mut().enumerate() {
        definition.may_leave_padding = super::functions::has_padded_clause(definition);
        if definition.may_leave_padding {
            leaving.push_back(index);
        }
    }
    while let Some(child) = leaving.pop_front() {
        for &parent in &dependents[child] {
            if !definitions[parent].may_leave_padding {
                definitions[parent].may_leave_padding = true;
                leaving.push_back(parent);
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
