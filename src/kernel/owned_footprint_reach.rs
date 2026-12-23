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

use std::collections::{BTreeMap, VecDeque};

use super::CompositeResourceDefinition;

/// Mark each definition whose footprint is read from memory: a recursive or
/// matched body, a witness, an iterated clause, a condition or a range that
/// loads, or a contained family that has one. Decided once per definition.
pub(super) fn propagate_footprint_reads(
    definitions: &mut [CompositeResourceDefinition],
    dependents: &[Vec<usize>],
) {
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

/// Whether a program term of a definition is the same in every state. Every
/// form not listed counts as a read.
fn state_free_program(expression: &super::ProgramExpression) -> bool {
    use super::ProgramExpression as E;
    match expression {
        E::Value(_) | E::Variable(_) => true,
        E::Add(a, b) | E::Subtract(a, b) | E::Multiply(a, b) => {
            state_free_program(a) && state_free_program(b)
        }
        E::PointerOffsetBytes { pointer, .. } | E::Subobject { pointer, .. } => {
            state_free_program(pointer)
        }
        E::Cast { expression, .. } => state_free_program(expression),
        E::AddressOf(place) => match place.as_ref() {
            E::Index(a, b) => state_free_program(a) && state_free_program(b),
            _ => false,
        },
        _ => false,
    }
}

/// The same for a specification term.
fn state_free_spec(expression: &super::SpecExpression) -> bool {
    use super::SpecExpression as E;
    match expression {
        E::Value(_) => true,
        E::ProgramExpression(expression) => state_free_program(expression),
        E::Add(a, b) | E::Subtract(a, b) | E::Multiply(a, b) => {
            state_free_spec(a) && state_free_spec(b)
        }
        E::Negate(a) | E::Cast(a, _) | E::PointerCoercion(a, _) => state_free_spec(a),
        _ => false,
    }
}

fn state_free_condition(condition: &super::SpecProposition) -> bool {
    use super::SpecProposition as P;
    match condition {
        P::Truth(_) => true,
        P::Comparison { left, right, .. } => state_free_spec(left) && state_free_spec(right),
        P::And(a, b) | P::Or(a, b) | P::Implies(a, b) => {
            state_free_condition(a) && state_free_condition(b)
        }
        P::Not(a) => state_free_condition(a),
        _ => false,
    }
}

fn footprint_reads_memory(definition: &CompositeResourceDefinition) -> bool {
    use super::{ResourceQuantity, ResourceTerm};
    definition.is_recursive()
        || definition.matched.is_some()
        || !definition.witnesses.is_empty()
        || definition
            .condition
            .as_ref()
            .is_some_and(|condition| !state_free_condition(condition))
        || definition.contains.iter().any(|spec| {
            matches!(spec.quantity(), ResourceQuantity::Count(count) if !state_free_program(count))
        })
        || definition.contains.iter().any(|spec| match spec.term() {
            ResourceTerm::Memory(segment) => {
                segment.guard.is_some()
                    || !(state_free_program(&segment.base)
                        && state_free_program(&segment.start)
                        && state_free_program(&segment.end))
            }
            ResourceTerm::Composite { arguments, .. } | ResourceTerm::Token { arguments, .. } => {
                !arguments.iter().all(state_free_spec)
            }
            // An authority over a population covers no bytes.
            ResourceTerm::PopulationAuthority { .. } => false,
            _ => true,
        })
}

pub(super) fn propagate_owned_footprint_reach(definitions: &mut [CompositeResourceDefinition]) {
    let by_name: BTreeMap<&str, usize> = definitions
        .iter()
        .enumerate()
        .map(|(index, definition)| (definition.name(), index))
        .collect();
    let mut references = vec![Vec::new(); definitions.len()];
    let mut unnamed = vec![false; definitions.len()];
    for (parent, definition) in definitions.iter().enumerate() {
        unnamed[parent] = definition.is_recursive()
            || (definition.has_model_fields() && !definition.witnesses.is_empty());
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
    let mut pending: VecDeque<usize> = (0..definitions.len())
        .filter(|&index| unnamed[index])
        .collect();
    while let Some(child) = pending.pop_front() {
        for &parent in &dependents[child] {
            if !unnamed[parent] {
                unnamed[parent] = true;
                pending.push_back(parent);
            }
        }
    }
    crate::instrumentation::record_deterministic_work(
        definitions.len() + references.iter().map(Vec::len).sum::<usize>(),
    );
    for (definition, unnamed) in definitions.iter_mut().zip(unnamed) {
        definition.owned_footprint_unnamed = unnamed;
    }
}

/// Kosaraju's two passes, iteratively: each node and edge is visited twice.
pub(super) fn strongly_connected_components(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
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
