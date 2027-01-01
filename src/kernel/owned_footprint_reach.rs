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
/// loads, or a contained family that has one. Decided once per definition.
pub(super) fn propagate_footprint_reads(
    definitions: &mut [CompositeResourceDefinition],
    dependents: &[Vec<usize>],
) {
    propagate_reads_of_owned_cells(definitions, dependents);
    let shown = find_shown_arguments(definitions, dependents);
    for (definition, shown) in definitions.iter_mut().zip(shown) {
        definition.shown_arguments = shown;
    }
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
/// term that must be the same in every state. An arm of a `match` also owns
/// the `outer` cells of the clauses outside it.
#[derive(Default)]
struct OwnedCells<'a, 'outer> {
    cells: HashMap<&'a super::ProgramExpression, BTreeMap<u64, u64>>,
    outer: Option<&'outer OwnedCells<'a, 'outer>>,
}

impl<'a> OwnedCells<'a, '_> {
    fn own(&mut self, segment: &'a super::MemorySegment) {
        let (Some(start), Some(end)) = (constant(&segment.start), constant(&segment.end)) else {
            return;
        };
        let width = u64::from(segment.element_width);
        // `owns a[1];` owns what `owns a[1..2];` does.
        let (array, first) = match &segment.base {
            super::ProgramExpression::AddressOf(place) => match place.as_ref() {
                super::ProgramExpression::Index(array, index) => match constant(index) {
                    Some(index) => (array.as_ref(), index * width),
                    None => (&segment.base, 0),
                },
                _ => (&segment.base, 0),
            },
            base => (base, 0),
        };
        let (root, offset) = root_and_offset(array);
        let offset = offset + first;
        if start < end {
            self.cells
                .entry(root)
                .or_default()
                .insert(offset + start * width, offset + end * width);
        }
    }

    /// Whether one owned range holds the `width` bytes at `pointer`, such as a
    /// field of a struct owned whole. One ordered lookup in each body.
    fn cover(&self, pointer: &'a super::ProgramExpression, width: u32) -> bool {
        crate::instrumentation::record_deterministic_work(1);
        let (root, offset) = root_and_offset(pointer);
        self.holds(root, offset, offset + u64::from(width))
            || self
                .outer
                .is_some_and(|outer| outer.holds(root, offset, offset + u64::from(width)))
    }

    fn holds(&self, root: &'a super::ProgramExpression, start: u64, end: u64) -> bool {
        self.cells
            .get(root)
            .and_then(|ranges| ranges.range(..=start).next_back())
            .is_some_and(|(_, owned_end)| end <= *owned_end)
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
fn fixed_program<'a>(expression: &'a super::ProgramExpression, owned: &OwnedCells<'a, '_>) -> bool {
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
fn fixed_spec<'a>(expression: &'a super::SpecExpression, owned: &OwnedCells<'a, '_>) -> bool {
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

fn is_parameter(expression: &super::SpecExpression, name: &super::BindingName) -> bool {
    use super::SpecExpression as E;
    match expression {
        E::ProgramExpression(super::ProgramExpression::Variable(variable)) => variable == name,
        E::PointerCoercion(inner, _) => is_parameter(inner, name),
        _ => false,
    }
}

fn is_null(expression: &super::SpecExpression) -> bool {
    use super::SpecExpression as E;
    match expression {
        E::ProgramExpression(super::ProgramExpression::Cast { expression, .. }) => {
            constant(expression) == Some(0)
        }
        E::ProgramExpression(super::ProgramExpression::Value(value)) | E::Value(value) => {
            value.pointer().is_some_and(super::Pointer::is_null)
                || constant(&super::ProgramExpression::Value(value.clone())) == Some(0)
        }
        E::PointerCoercion(inner, _) | E::Cast(inner, _) => is_null(inner),
        _ => false,
    }
}

/// Whether `fact` says that `name` is null (`equal`) or that it is not.
fn compares_with_null(
    fact: &super::SpecProposition,
    name: &super::BindingName,
    equal: bool,
) -> bool {
    use super::SpecProposition as P;
    match fact {
        P::Not(inner) => compares_with_null(inner, name, !equal),
        P::Comparison {
            left,
            operator,
            right,
        } => {
            *operator
                == if equal {
                    super::ComparisonOperator::Equal
                } else {
                    super::ComparisonOperator::NotEqual
                }
                && (is_parameter(left, name) && is_null(right)
                    || is_parameter(right, name) && is_null(left))
        }
        _ => false,
    }
}

/// Whether owning `clauses` and `children` shows `parameter` live or null: a
/// clause owns a byte of what it points to or its allocation, or passes it to a
/// family that shows it.
fn body_shows(
    parameter: &super::BindingName,
    clauses: &[super::ResourceSpec],
    children: &[super::ResourceChildSpec],
    shown: &HashMap<String, Vec<bool>>,
) -> bool {
    let passes = |family: &str, arguments: &[super::SpecExpression]| {
        shown.get(family).is_some_and(|shown| {
            arguments
                .iter()
                .zip(shown)
                .any(|(argument, shown)| *shown && is_parameter(argument, parameter))
        })
    };
    let variable = super::ProgramExpression::Variable(parameter.clone());
    let mut owned = OwnedCells::default();
    for spec in clauses {
        if spec.access() != super::ResourceAccessMode::Own
            || spec.guard().is_some()
            || spec.view_iteration.is_some()
            || !matches!(spec.quantity(), super::ResourceQuantity::One)
        {
            continue;
        }
        match spec.term() {
            super::ResourceTerm::Memory(segment) if segment.guard.is_none() => owned.own(segment),
            super::ResourceTerm::Composite {
                name, arguments, ..
            } if passes(name, arguments) => return true,
            super::ResourceTerm::Token {
                name, arguments, ..
            } if name == super::ResourceFact::ALLOCATION_RESOURCE_NAME
                && arguments
                    .first()
                    .is_some_and(|start| is_parameter(start, parameter)) =>
            {
                return true;
            }
            _ => {}
        }
    }
    owned.cells.contains_key(&variable)
        || children
            .iter()
            .any(|child| passes(&child.resource, &child.arguments))
}

/// Decide, for each family and pointer parameter, whether a held instance shows
/// the argument live or null. A family is asked again only when one it names
/// shows a further parameter.
fn find_shown_arguments(
    definitions: &[CompositeResourceDefinition],
    dependents: &[Vec<usize>],
) -> Vec<Vec<bool>> {
    let mut shown: HashMap<String, Vec<bool>> = HashMap::new();
    let mut pending: VecDeque<usize> = (0..definitions.len()).collect();
    while let Some(index) = pending.pop_front() {
        crate::instrumentation::record_deterministic_work(1);
        let definition = &definitions[index];
        let flags: Vec<bool> = definition
            .parameters
            .iter()
            .map(|parameter| {
                let name = &parameter.binding_name().clone();
                if definition.sealed
                    || definition.payloads.is_some()
                    || !parameter.program_type().is_pointer()
                {
                    return false;
                }
                if definition
                    .condition
                    .as_ref()
                    .is_some_and(|condition| !compares_with_null(condition, name, false))
                {
                    return false;
                }
                body_shows(name, &definition.contains, &definition.children, &shown)
                    || definition.matched.as_ref().is_some_and(|matched| {
                        matched.arms.iter().all(|arm| {
                            arm.facts
                                .iter()
                                .any(|fact| compares_with_null(fact, name, true))
                                || body_shows(name, &arm.contains, &arm.children, &shown)
                        })
                    })
            })
            .collect();
        let before = shown.insert(definition.name().to_owned(), flags.clone());
        if before.unwrap_or_default() != flags && flags.contains(&true) {
            pending.extend(&dependents[index]);
        }
    }
    definitions
        .iter()
        .map(|definition| shown.remove(definition.name()).unwrap_or_default())
        .collect()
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

/// The atomic child has fixed storage. Each opening may also transfer
/// tokens and either a prefix or units of a fixed footprint. The sample
/// determines the extent or count independently of the protected bytes.
pub(super) fn supports_shared_input(
    name: &str,
    definitions: &[CompositeResourceDefinition],
) -> bool {
    use super::ResourceChildField;
    let lookup = |name: &str| {
        definitions
            .binary_search_by(|item| item.name().cmp(name))
            .ok()
            .map(|index| &definitions[index])
    };
    let Some(definition) = lookup(name) else {
        return false;
    };
    let [child] = definition.children.as_slice() else {
        return false;
    };
    // Alongside abstract tokens allow one initialized prefix whose base is
    // a fixed parameter and whose extent is the sampled field. Its first
    // element decides whether the opening can bring any bytes into scope.
    let Some(schema) = definition.instance_field_schema() else {
        return false;
    };
    let [(field, _)] = schema.fields() else {
        return false;
    };
    let mut storage = false;
    if !definition.contains.iter().all(|spec| {
        if let super::ResourceTerm::Composite { name, arguments, .. } = spec.term() {
            let Some(body) = lookup(name) else {
                return false;
            };
            // A member with no footprint transfers like a token, at any
            // checked quantity. It occupies no part of the shared storage.
            if body.has_empty_body() {
                return spec.access() == super::ResourceAccessMode::Own;
            }
            if storage {
                return false;
            }
            storage = true;
            // The sample chooses the number of units. One unit names
            // fixed, initialized storage independently of that sample.
            return spec.access() == super::ResourceAccessMode::Own
                && matches!(spec.quantity(), super::ResourceQuantity::Count(super::ProgramExpression::Variable(count))
                    if count.source_name() == field)
                && arguments.iter().all(|argument| matches!(argument.as_program(),
                    Some(super::ProgramExpression::Variable(name))
                    if definition.parameters().iter().any(|p| p.binding_name() == name)))
                && !body.is_sealed()
                && body.has_argument_direct_body()
                && body.contains().iter().all(|member| {
                    member.memory_segment().is_some_and(|segment| {
                        !segment.uninitialized && matches!(
                            (constant(&segment.start), constant(&segment.end)),
                            (Some(start), Some(end)) if start < end)
                    })
                });
        }
        if let super::ResourceTerm::Memory(segment) = spec.term() {
            if storage {
                return false;
            }
            storage = true;
            return spec.access() == super::ResourceAccessMode::Own
                && spec.quantity() == &super::ResourceQuantity::One
                && !segment.uninitialized
                && segment.element_width == 4
                && segment.guard.is_none()
                && constant(&segment.start) == Some(0)
                && matches!(&segment.base, super::ProgramExpression::Variable(_))
                && matches!(&segment.end, super::ProgramExpression::Variable(end)
                    if end.source_name() == field);
        }
        matches!(spec.term(), super::ResourceTerm::Token { name, .. }
            if name != super::ResourceFact::ALLOCATION_RESOURCE_NAME
                && !super::primitives::is_reference_loan_family(name))
    }) || !definition.resource_parameters.is_empty()
        || !definition.witnesses.is_empty()
        || definition.matched.is_some()
        || definition.payloads.is_some()
        || definition.condition.is_some()
        || definition.population_reach == super::primitives::PopulationReach::Managed
        || definition.facts_read_counts
        || definition.facts_claim_liveness
        || definition.footprint_reads_memory
        || !definition.footprint_reads_only_owned_cells
        || child.field_bindings.as_slice() != [ResourceChildField::Parent(0)]
        || !lookup(&child.resource).is_some_and(|leaf| leaf.is_sealed())
    {
        return false;
    }
    // The general footprint analysis considers the addresses in a body.
    // Here its facts must also be independent of all other state.
    definition.facts.iter().all(is_model_fact)
}

/// True when the fact depends only on the parameters and model of the
/// enclosing resource. Reading it requires no storage or other capability.
pub(super) fn is_model_fact(fact: &super::SpecProposition) -> bool {
    use super::spec::walk::{SpecNode, Visit, spec_tree_all};
    use super::{SpecExpression as E, SpecProposition as P};
    spec_tree_all(SpecNode::Proposition(fact), |node| match node {
        SpecNode::Proposition(
            P::Truth(_)
            | P::Comparison { .. }
            | P::And(..)
            | P::Or(..)
            | P::Implies(..)
            | P::Not(_),
        )
        | SpecNode::Expression(
            E::ResourceField { .. }
            | E::Value(_)
            | E::Add(..)
            | E::Subtract(..)
            | E::Multiply(..)
            | E::Negate(_)
            | E::Cast(..)
            | E::PointerCoercion(..),
        ) => Visit::Descend,
        SpecNode::Expression(E::ProgramExpression(expression))
            if fixed_program(expression, &OwnedCells::default()) =>
        {
            Visit::Skip
        }
        _ => Visit::Stop(()),
    })
}

/// Whether the clause's own terms read only `owned` cells. A contained family
/// is judged by its own definition.
fn fixed_clause<'a>(spec: &'a super::ResourceSpec, owned: &OwnedCells<'a, '_>) -> bool {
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
        || !definition
            .contains
            .iter()
            .all(|spec| fixed_clause(spec, &OwnedCells::default()))
}

/// Whether every clause of the body is owned outright and reads only cells an
/// earlier clause owns. Then no write can change what the instance covers
/// while it is held folded: the first clause that would differ is read from
/// cells that are the instance's own. The arm of a `match`, and every field of
/// a named child, is chosen by the instance's fields, which are part of what is
/// held. Linear in the body.
fn body_reads_only_owned_cells(
    definition: &CompositeResourceDefinition,
    names: &BTreeSet<String>,
) -> bool {
    if !definition.witnesses.is_empty()
        || definition
            .condition
            .as_ref()
            .is_some_and(|condition| !state_free_condition(condition))
    {
        return false;
    }
    let mut owned = OwnedCells::default();
    clauses_read_only_owned_cells(
        &definition.contains,
        &definition.children,
        names,
        &mut owned,
    ) && definition.matched.iter().all(|body| {
        body.arms.iter().all(|arm| {
            let mut inside = OwnedCells {
                cells: HashMap::new(),
                outer: Some(&owned),
            };
            clauses_read_only_owned_cells(&arm.contains, &arm.children, names, &mut inside)
        })
    })
}

/// The same for the clauses of the unmatched body or of one arm, adding the
/// cells they own to `owned`. Named children come after the other clauses. A
/// family `names` lacks has no body to judge.
fn clauses_read_only_owned_cells<'a>(
    contains: &'a [super::ResourceSpec],
    children: &'a [super::ResourceChildSpec],
    names: &BTreeSet<String>,
    owned: &mut OwnedCells<'a, '_>,
) -> bool {
    contains.iter().all(|spec| {
        crate::instrumentation::record_deterministic_work(1);
        let plain = spec.access() == super::ResourceAccessMode::Own
            && spec.guard().is_none()
            && spec.view_iteration.is_none();
        let defined = !matches!(spec.term(), super::ResourceTerm::Composite { .. })
            || spec
                .contained_definition_name()
                .is_some_and(|name| names.contains(name));
        if !plain || !defined || !fixed_clause(spec, owned) {
            return false;
        }
        // A counted clause may own nothing.
        if let super::ResourceTerm::Memory(segment) = spec.term()
            && matches!(spec.quantity(), super::ResourceQuantity::One)
        {
            owned.own(segment);
        }
        true
    }) && children.iter().all(|child| {
        crate::instrumentation::record_deterministic_work(1);
        names.contains(&child.resource)
            && child
                .arguments
                .iter()
                .all(|argument| fixed_spec(argument, owned))
    })
}

/// Mark each definition that owns every cell its footprint is read from,
/// itself and through every family it contains or names as a child. One pass
/// over the bodies, then each definition is unmarked at most once, so a
/// recursive family is not unrolled.
fn propagate_reads_of_owned_cells(
    definitions: &mut [CompositeResourceDefinition],
    dependents: &[Vec<usize>],
) {
    let names: BTreeSet<String> = definitions
        .iter()
        .map(|definition| definition.name().to_owned())
        .collect();
    for definition in definitions.iter_mut() {
        definition.footprint_reads_only_owned_cells =
            body_reads_only_owned_cells(definition, &names);
    }
    let mut reaching: VecDeque<usize> = (0..definitions.len())
        .filter(|&index| !definitions[index].footprint_reads_only_owned_cells)
        .collect();
    while let Some(child) = reaching.pop_front() {
        for &parent in &dependents[child] {
            crate::instrumentation::record_deterministic_work(1);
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
mod scaling_tests {
    include!("../scaling_tests/kernel/owned_footprint_reach.rs");
}
