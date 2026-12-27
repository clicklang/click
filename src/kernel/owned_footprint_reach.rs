//! Which resource definitions own memory no clause instance names.
//!
//! A held resource's owned footprint is derived from its definitions
//! (`OwnedFootprintDerivation` in `functions.rs`): each owned clause of each
//! body, with the parameters bound to the arguments, and the same for every
//! contained family and named child. That descent follows definitions, so it
//! is finite exactly when no definition can reach itself. A definition on a
//! cycle -- a recursive family, directly or through another -- owns one set
//! of clause instances per node, however many nodes are live, and an
//! instance body that binds an existential witness owns memory at an address
//! no argument spells. Either owns memory the derivation cannot name, and so
//! does every definition that contains or names one as a child. This is
//! decided once, when the definitions are installed, in time linear in the
//! definitions and the family references between them; a footprint
//! derivation only reads the flag.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

use super::CompositeResourceDefinition;

/// Mark each definition whose footprint is read from memory: a recursive or
/// matched body, a witness, an iterated clause, a condition or a range that
/// loads, a named child whose argument loads, or a contained family that has
/// one. Decided once per definition.
pub(super) fn propagate_footprint_reads(
    definitions: &mut [CompositeResourceDefinition],
    dependents: &[Vec<usize>],
) {
    propagate_reads_of_owned_cells(definitions, dependents);
    for definition in definitions.iter_mut() {
        definition.footprint_reads_memory = footprint_reads_memory(definition);
    }
    let mut reaching: VecDeque<usize> = (0..definitions.len())
        .filter(|&index| definitions[index].footprint_reads_memory)
        .collect();
    while let Some(child) = reaching.pop_front() {
        for &parent in &dependents[child] {
            if !definitions[parent].footprint_reads_memory {
                definitions[parent].footprint_reads_memory = true;
                reaching.push_back(parent);
            }
        }
    }
}

/// The bytes a body owns whenever its clauses hold, by root pointer: the end
/// of each constant range, by its first byte offset. Empty for a
/// term that must be the same in every state.
#[derive(Default)]
struct OwnedCells<'a>(HashMap<&'a super::ProgramExpression, BTreeMap<u64, u64>>);

impl<'a> OwnedCells<'a> {
    fn own(&mut self, segment: &'a super::MemorySegment) {
        let (Some(start), Some(end)) = (constant(&segment.start), constant(&segment.end)) else {
            return;
        };
        let (root, offset) = root_and_offset(&segment.base);
        let width = u64::from(segment.element_width);
        if start < end {
            self.0
                .entry(root)
                .or_default()
                .insert(offset + start * width, offset + end * width);
        }
    }

    /// Whether one owned range holds the `width` bytes at `pointer`, such as a
    /// field of a struct owned whole. One ordered lookup.
    fn cover(&self, pointer: &'a super::ProgramExpression, width: u32) -> bool {
        let (root, offset) = root_and_offset(pointer);
        self.0
            .get(root)
            .and_then(|ranges| ranges.range(..=offset).next_back())
            .is_some_and(|(_, owned_end)| offset + u64::from(width) <= *owned_end)
    }
}

fn constant(expression: &super::ProgramExpression) -> Option<u64> {
    match expression {
        super::ProgramExpression::Value(value) => value
            .machine_literal()
            .and_then(|literal| i32::try_from(literal.bits()).ok())
            .and_then(|value| u64::try_from(value).ok()),
        _ => None,
    }
}

fn root_and_offset(mut pointer: &super::ProgramExpression) -> (&super::ProgramExpression, u64) {
    use super::ProgramExpression as E;
    let mut offset = 0;
    loop {
        match pointer {
            E::PointerOffsetBytes {
                pointer: inner,
                bytes: super::LayoutOffset::Bytes(bytes),
            } => {
                offset += u64::from(*bytes);
                pointer = inner;
            }
            E::Subobject { pointer: inner, .. } => pointer = inner,
            E::AddressOf(place) => match place.as_ref() {
                E::Load(inner) | E::TypedLoad { pointer: inner, .. } => pointer = inner,
                _ => return (pointer, offset),
            },
            _ => return (pointer, offset),
        }
    }
}

/// Whether a program term of a definition reads only `owned` cells. Every
/// form not listed counts as another read.
fn fixed_program<'a>(expression: &'a super::ProgramExpression, owned: &OwnedCells<'a>) -> bool {
    use super::ProgramExpression as E;
    match expression {
        E::Value(_) | E::Variable(_) => true,
        E::Add(a, b) | E::Subtract(a, b) | E::Multiply(a, b) => {
            fixed_program(a, owned) && fixed_program(b, owned)
        }
        E::PointerOffsetBytes { pointer, .. } | E::Subobject { pointer, .. } => {
            fixed_program(pointer, owned)
        }
        E::Cast { expression, .. } => fixed_program(expression, owned),
        E::AddressOf(place) => match place.as_ref() {
            E::Index(a, b) => fixed_program(a, owned) && fixed_program(b, owned),
            _ => false,
        },
        E::Load(pointer) => owned.cover(pointer, 4) && fixed_program(pointer, owned),
        E::TypedLoad {
            pointer,
            value_type,
            volatile: false,
            ..
        } => owned.cover(pointer, value_type.byte_width()) && fixed_program(pointer, owned),
        _ => false,
    }
}

/// The same for a specification term.
fn fixed_spec<'a>(expression: &'a super::SpecExpression, owned: &OwnedCells<'a>) -> bool {
    use super::SpecExpression as E;
    match expression {
        E::Value(_) => true,
        E::ProgramExpression(expression) => fixed_program(expression, owned),
        E::Add(a, b) | E::Subtract(a, b) | E::Multiply(a, b) => {
            fixed_spec(a, owned) && fixed_spec(b, owned)
        }
        E::Negate(a) | E::Cast(a, _) | E::PointerCoercion(a, _) => fixed_spec(a, owned),
        E::MemoryLoad {
            point: super::SpecPoint::Current,
            pointer,
            value_type,
            ..
        } => match pointer.as_ref() {
            E::ProgramExpression(pointer) => {
                owned.cover(pointer, value_type.byte_width()) && fixed_program(pointer, owned)
            }
            _ => false,
        },
        _ => false,
    }
}

fn state_free_condition(condition: &super::SpecProposition) -> bool {
    use super::SpecProposition as P;
    let state_free = |term| fixed_spec(term, &OwnedCells::default());
    match condition {
        P::Truth(_) => true,
        P::Comparison { left, right, .. } => state_free(left) && state_free(right),
        P::And(a, b) | P::Or(a, b) | P::Implies(a, b) => {
            state_free_condition(a) && state_free_condition(b)
        }
        P::Not(a) => state_free_condition(a),
        _ => false,
    }
}

/// Whether the clause's own terms read only `owned` cells. A contained family
/// is judged by its own definition.
fn fixed_clause<'a>(spec: &'a super::ResourceSpec, owned: &OwnedCells<'a>) -> bool {
    use super::{ResourceQuantity, ResourceTerm};
    (match spec.quantity() {
        ResourceQuantity::One => true,
        ResourceQuantity::Count(count) => fixed_program(count, owned),
    }) && match spec.term() {
        ResourceTerm::Memory(segment) => {
            segment.guard.is_none()
                && fixed_program(&segment.base, owned)
                && fixed_program(&segment.start, owned)
                && fixed_program(&segment.end, owned)
        }
        ResourceTerm::Composite { arguments, .. } | ResourceTerm::Token { arguments, .. } => {
            arguments.iter().all(|argument| fixed_spec(argument, owned))
        }
        // An authority over a population covers no bytes.
        ResourceTerm::PopulationAuthority { .. } => true,
        _ => false,
    }
}

fn footprint_reads_memory(definition: &CompositeResourceDefinition) -> bool {
    definition.is_recursive()
        || definition.matched.is_some()
        || !definition.witnesses.is_empty()
        || definition
            .condition
            .as_ref()
            .is_some_and(|condition| !state_free_condition(condition))
        || !definition.contains.iter().all(|spec| {
            spec.guard().is_none_or(state_free_condition)
                && fixed_clause(spec, &OwnedCells::default())
        })
        || !definition
            .children
            .iter()
            .flat_map(|child| &child.arguments)
            .all(|argument| fixed_spec(argument, &OwnedCells::default()))
}

/// Whether every clause of the body is owned outright and reads only cells an
/// earlier clause owns. Then no write can change what the instance covers
/// while it is held folded: the first clause that would differ is read from
/// cells that are the instance's own. Linear in the body.
fn body_reads_only_owned_cells(definition: &CompositeResourceDefinition) -> bool {
    if definition.matched.is_some()
        || !definition.witnesses.is_empty()
        || !definition.children.is_empty()
        || definition
            .condition
            .as_ref()
            .is_some_and(|condition| !state_free_condition(condition))
    {
        return false;
    }
    let mut owned = OwnedCells::default();
    definition.contains.iter().all(|spec| {
        let plain = spec.access() == super::ResourceAccessMode::Own
            && spec.guard().is_none()
            && spec.view_iteration.is_none();
        if !plain || !fixed_clause(spec, &owned) {
            return false;
        }
        // A counted clause may own nothing.
        if let super::ResourceTerm::Memory(segment) = spec.term()
            && matches!(spec.quantity(), super::ResourceQuantity::One)
        {
            owned.own(segment);
        }
        true
    })
}

/// Mark each definition that owns every cell its footprint is read from,
/// itself and through every family it contains.
fn propagate_reads_of_owned_cells(
    definitions: &mut [CompositeResourceDefinition],
    dependents: &[Vec<usize>],
) {
    let names: BTreeSet<String> = definitions
        .iter()
        .map(|definition| definition.name().to_owned())
        .collect();
    for definition in definitions.iter_mut() {
        definition.footprint_reads_only_owned_cells = body_reads_only_owned_cells(definition)
            && definition.contains.iter().all(|spec| {
                !matches!(spec.term(), super::ResourceTerm::Composite { .. })
                    || spec
                        .contained_definition_name()
                        .is_some_and(|name| names.contains(name))
            });
    }
    let mut reaching: VecDeque<usize> = (0..definitions.len())
        .filter(|&index| !definitions[index].footprint_reads_only_owned_cells)
        .collect();
    while let Some(child) = reaching.pop_front() {
        for &parent in &dependents[child] {
            if definitions[parent].footprint_reads_only_owned_cells {
                definitions[parent].footprint_reads_only_owned_cells = false;
                reaching.push_back(parent);
            }
        }
    }
}

pub(super) fn propagate_owned_footprint_reach(definitions: &mut [CompositeResourceDefinition]) {
    let by_name: BTreeMap<&str, usize> = definitions
        .iter()
        .enumerate()
        .map(|(index, definition)| (definition.name(), index))
        .collect();
    let mut references = vec![Vec::new(); definitions.len()];
    let mut unnamed = vec![false; definitions.len()];
    let mut holds_abstract = vec![false; definitions.len()];
    for (parent, definition) in definitions.iter().enumerate() {
        unnamed[parent] = definition.is_recursive()
            || (definition.has_model_fields() && !definition.witnesses.is_empty());
        holds_abstract[parent] = definition.is_sealed()
            || definition.clauses().any(|spec| {
                spec.access() == super::ResourceAccessMode::Own
                    && matches!(spec.term(), super::ResourceTerm::Token { name, .. }
                        if super::primitives::token_may_hold_memory(name))
            });
        // A name this set does not define is a token family, which owns no
        // bytes; a composite or instance fact of an undefined family is
        // refused where the derivation meets it.
        for name in definition.referenced_family_names() {
            if let Some(&child) = by_name.get(name) {
                references[parent].push(child);
            }
        }
    }
    for component in strongly_connected_components(&references) {
        if component.len() > 1 {
            for index in component {
                unnamed[index] = true;
            }
        }
    }
    for (index, children) in references.iter().enumerate() {
        if children.contains(&index) {
            unnamed[index] = true;
        }
    }
    let mut dependents = vec![Vec::new(); definitions.len()];
    for (parent, children) in references.iter().enumerate() {
        for &child in children {
            dependents[child].push(parent);
        }
    }
    for flags in [&mut unnamed, &mut holds_abstract] {
        let mut pending: VecDeque<usize> = (0..definitions.len())
            .filter(|&index| flags[index])
            .collect();
        while let Some(child) = pending.pop_front() {
            for &parent in &dependents[child] {
                if !flags[parent] {
                    flags[parent] = true;
                    pending.push_back(parent);
                }
            }
        }
    }
    crate::instrumentation::record_deterministic_work(
        definitions.len() + references.iter().map(Vec::len).sum::<usize>(),
    );
    for (definition, (unnamed, holds_abstract)) in definitions
        .iter_mut()
        .zip(unnamed.into_iter().zip(holds_abstract))
    {
        definition.owned_footprint_unnamed = unnamed;
        definition.owns_an_abstract_resource = holds_abstract;
    }
}

/// Kosaraju's two passes, iteratively: each node and edge is visited twice.
pub fn strongly_connected_components(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let count = edges.len();
    let mut order = Vec::with_capacity(count);
    let mut visited = vec![false; count];
    for root in 0..count {
        if visited[root] {
            continue;
        }
        visited[root] = true;
        let mut stack = vec![(root, 0usize)];
        while let Some((node, next)) = stack.last_mut() {
            if let Some(&child) = edges[*node].get(*next) {
                *next += 1;
                if !visited[child] {
                    visited[child] = true;
                    stack.push((child, 0));
                }
            } else {
                order.push(*node);
                stack.pop();
            }
        }
    }
    let mut reversed = vec![Vec::new(); count];
    for (node, children) in edges.iter().enumerate() {
        for &child in children {
            reversed[child].push(node);
        }
    }
    let mut assigned = vec![false; count];
    let mut components = Vec::new();
    for &root in order.iter().rev() {
        if assigned[root] {
            continue;
        }
        assigned[root] = true;
        let mut component = Vec::new();
        let mut stack = vec![root];
        while let Some(node) = stack.pop() {
            component.push(node);
            for &parent in &reversed[node] {
                if !assigned[parent] {
                    assigned[parent] = true;
                    stack.push(parent);
                }
            }
        }
        components.push(component);
    }
    components
}

#[cfg(test)]
mod tests {
    use super::super::{
        InstanceId, ProgramExpression, ProgramParameter, ProgramType, ResourceChildSpec,
        SpecExpression, SpecPoint, Variable, propagate_body_reach,
    };
    use super::*;

    #[test]
    fn a_child_whose_argument_loads_makes_the_footprint_read_memory() {
        let pointer = || SpecExpression::ProgramExpression(ProgramExpression::Variable("p".into()));
        let load = SpecExpression::MemoryLoad {
            point: SpecPoint::Current,
            pointer: Box::new(pointer()),
            value_type: ProgramType::Int32,
            exact: false,
        };
        for (argument, reads) in [(pointer(), false), (load, true)] {
            let family = |name: &str| {
                CompositeResourceDefinition::new(
                    name,
                    vec![ProgramParameter::new("p", ProgramType::Int32.ptr())],
                    None,
                    false,
                    vec![],
                    vec![],
                )
            };
            let parent = family("parent").with_children(vec![ResourceChildSpec {
                name: "child".into(),
                resource: "child".into(),
                binding: InstanceId::from_variable(Variable(1)),
                arguments: vec![argument],
                field_bindings: vec![],
            }]);
            let mut definitions = [family("child"), parent];
            propagate_body_reach(&mut definitions);
            assert_eq!(definitions[1].footprint_reads_memory(), reads);
        }
    }
}
