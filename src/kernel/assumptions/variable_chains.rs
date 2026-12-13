//! Incremental paths of recorded strict signed orders. The weighted union
//! forest keeps ranks stable when paths join; no variable identifier order
//! is interpreted as a numeric fact.
use super::*;
use crate::persistent::PersistentMap;
use std::sync::{Arc, OnceLock};

#[derive(Clone, Debug, Default)]
pub(in crate::kernel) struct VariableChains {
    sources: PersistentMap<(Variable, Variable), ()>,
    graph: Arc<OnceLock<ChainGraph>>,
}

#[derive(Clone, Debug, Default)]
struct ChainGraph {
    nodes: PersistentMap<Variable, ChainNode>,
}

#[derive(Clone, Debug)]
struct ChainNode {
    parent: Variable,
    delta: i64,
    first: i64,
    members: imbl::Vector<Variable>,
}

pub(in crate::kernel) struct ChainSpan<'a> {
    pub root: Variable,
    pub rank: usize,
    pub members: &'a imbl::Vector<Variable>,
}

impl ChainGraph {
    fn root(&self, mut variable: Variable) -> Option<(Variable, i64)> {
        let mut position = 0i64;
        loop {
            crate::instrumentation::record_deterministic_work(1);
            let node = self.nodes.get(&variable)?;
            if node.parent == variable {
                return Some((variable, position));
            }
            position = position.checked_add(node.delta)?;
            variable = node.parent;
        }
    }

    fn span(&self, variable: Variable) -> Option<ChainSpan<'_>> {
        let (root, coordinate) = self.root(variable)?;
        let node = self.nodes.get(&root)?;
        Some(ChainSpan {
            root,
            rank: usize::try_from(coordinate.checked_sub(node.first)?).ok()?,
            members: &node.members,
        })
    }

    fn singleton(&mut self, variable: Variable) {
        if !self.nodes.contains_key(&variable) {
            self.nodes.insert(
                variable,
                ChainNode {
                    parent: variable,
                    delta: 0,
                    first: 0,
                    members: imbl::vector![variable],
                },
            );
        }
    }

    fn connect(&mut self, left: Variable, right: Variable) {
        if left == right {
            return;
        }
        self.singleton(left);
        self.singleton(right);
        let (Some((left_root, _)), Some((right_root, _))) = (self.root(left), self.root(right))
        else {
            return;
        };
        if left_root == right_root {
            return;
        }
        let mut left_node = self.nodes.get(&left_root).unwrap().clone();
        let mut right_node = self.nodes.get(&right_root).unwrap().clone();
        if left_node.members.back() != Some(&left) || right_node.members.front() != Some(&right) {
            // A branching edge does not put every vertex of its two paths in
            // order. Leave these paths separate and use ordinary reasoning.
            return;
        }
        let Ok(left_length) = i64::try_from(left_node.members.len()) else {
            return;
        };
        let mut members = left_node.members.clone();
        members.append(right_node.members.clone());
        if left_node.members.len() >= right_node.members.len() {
            let Some(delta) = left_node
                .first
                .checked_add(left_length)
                .and_then(|end| end.checked_sub(right_node.first))
            else {
                return;
            };
            right_node.parent = left_root;
            right_node.delta = delta;
            right_node.members.clear();
            left_node.members = members;
        } else {
            let Some(first) = right_node.first.checked_sub(left_length) else {
                return;
            };
            let Some(delta) = first.checked_sub(left_node.first) else {
                return;
            };
            left_node.parent = right_root;
            left_node.delta = delta;
            left_node.members.clear();
            right_node.first = first;
            right_node.members = members;
        }
        self.nodes.insert(left_root, left_node);
        self.nodes.insert(right_root, right_node);
    }
}

impl VariableChains {
    pub(super) fn adjust<'a>(&mut self, condition: impl Into<BooleanOperandView<'a>>, value: bool) {
        let Some(view) = retained_order_bounds::order_view(condition, value) else {
            return;
        };
        if view.format != MachineIntegerType::Int32
            || view.relation != super::super::machine_integer::Relation::Less
        {
            return;
        }
        let [Some(left), Some(right)] = view
            .operands
            .each_ref()
            .map(|operand| operand.operand_view().variable())
        else {
            return;
        };
        if crate::kernel::is_load_variable(left) || crate::kernel::is_load_variable(right) {
            return;
        }
        let (left, right) = (*left, *right);
        let edge = (left, right);
        if self.sources.contains_key(&edge) {
            return;
        }
        let graph = self
            .graph
            .get()
            .cloned()
            .or_else(|| self.sources.is_empty().then(ChainGraph::default));
        self.sources.insert(edge, ());
        let updated = OnceLock::new();
        if let Some(mut graph) = graph {
            graph.connect(left, right);
            let _ = updated.set(graph);
        }
        self.graph = Arc::new(updated);
    }

    pub(in crate::kernel) fn span(&self, variable: Variable) -> Option<ChainSpan<'_>> {
        if self.sources.is_empty() {
            return None;
        }
        self.graph
            .get_or_init(|| {
                let mut graph = ChainGraph::default();
                for ((left, right), _) in self.sources.iter() {
                    crate::instrumentation::record_deterministic_work(1);
                    graph.connect(*left, *right);
                }
                graph
            })
            .span(variable)
    }

    pub(in crate::kernel) fn shares_sources(&self, other: &Self) -> bool {
        self.sources.shares_root_with(&other.sources)
            || match (self.graph.get(), other.graph.get()) {
                (Some(left), Some(right)) => left.nodes.shares_root_with(&right.nodes),
                _ => false,
            }
    }
}

impl PureFactContext {
    pub(super) fn decide_from_variable_chain<'a>(
        &self,
        condition: impl Into<BooleanOperandView<'a>>,
    ) -> Option<bool> {
        if implicit_consulted_premises_capturing() {
            return None;
        }
        use crate::kernel::{
            MachineOperandView as V,
            machine_integer::{Relation, comparison::comparison_field_view},
        };
        let view = comparison_field_view(condition.into(), true)?;
        if view.format != MachineIntegerType::Int32 {
            return None;
        }
        let strict = match view.relation {
            Relation::Less => true,
            Relation::LessEqual => false,
            _ => return None,
        };
        let [lower, upper] = view
            .operands
            .each_ref()
            .map(|operand| operand.operand_view());
        let node = |term: V<'_>| {
            term.variable()
                .and_then(|variable| self.signed_variable_chains.span(*variable))
        };
        let lower_span = node(lower);
        let upper_span = node(upper);
        if let (Some(left), Some(right)) = (&lower_span, &upper_span)
            && left.root == right.root
            && (left.rank < right.rank || (!strict && left.rank == right.rank))
        {
            return Some(true);
        }
        let direct = |left: V<'_>, right: V<'_>| {
            self.signed_order_bounds
                .get_operand(left)
                .is_some_and(|bounds| {
                    use super::checked_scalar_facts::ScalarOperandKey as Key;
                    let format = MachineIntegerType::Int32;
                    let left = Key::for_format(format, left);
                    let right = Key::for_format(format, right);
                    bounds.operand_keys().any(|(lower, upper, _, outgoing)| {
                        outgoing
                            && Key::for_format(format, lower) == left
                            && Key::for_format(format, upper) == right
                    })
                })
        };
        if let Some(span) = upper_span {
            let first = crate::kernel::KernelTerm::variable(
                crate::kernel::KernelType::Program(crate::kernel::ProgramType::Int32),
                *span.members.front()?,
            );
            if upper.variable() != V::Shared(&first).variable() && direct(lower, V::Shared(&first))
            {
                return Some(true);
            }
        }
        if let Some(span) = lower_span {
            let last = crate::kernel::KernelTerm::variable(
                crate::kernel::KernelType::Program(crate::kernel::ProgramType::Int32),
                *span.members.back()?,
            );
            if lower.variable() != V::Shared(&last).variable() && direct(V::Shared(&last), upper) {
                return Some(true);
            }
        }
        None
    }
}

/// An exact symbolic array index. The base is returned separately so only
/// cells spelling that same base participate in the indexed path; `None`
/// stands for a bare index, whose base is the constant zero.
pub(in crate::kernel) fn array_index(
    offset: &AddressOffset,
) -> Option<(Option<&AddressOffset>, Variable, i64)> {
    let (base, index) = match offset.view() {
        OffsetView::Add(base, index) => (Some(base), index),
        _ => (None, offset),
    };
    let OffsetView::Int32Scaled {
        index: value,
        byte_width,
    } = index.view()
    else {
        return None;
    };
    let variable = value.operand_view().variable()?;
    (byte_width > 0 && !crate::kernel::is_load_variable(variable))
        .then_some((base, *variable, byte_width))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::test_terms::root_condition::*;
    use crate::kernel::test_terms::*;

    #[test]
    fn strict_paths_follow_values_not_variable_identifiers_or_insertion_order() {
        let variables = [
            Variable(901),
            Variable(103),
            Variable(507),
            Variable(211),
            Variable(809),
        ];
        for reverse in [false, true] {
            let mut context = PureFactContext::new();
            let mut broken = PureFactContext::new();
            let mut edges = variables.windows(2).collect::<Vec<_>>();
            if reverse {
                edges.reverse();
            }
            for pair in edges {
                let edge = signed_less_than(
                    machine_variable(MachineIntegerType::Int32, pair[0]),
                    machine_variable(MachineIntegerType::Int32, pair[1]),
                );
                context = context.assume_condition_field(edge.clone(), true);
                if pair[0] != variables[1] {
                    broken = broken.assume_condition_field(edge, true);
                }
            }
            let first = context.signed_variable_chains.span(variables[0]).unwrap();
            assert_eq!(first.members.iter().copied().collect::<Vec<_>>(), variables);
            for (position, variable) in variables.iter().enumerate() {
                let span = context.signed_variable_chains.span(*variable).unwrap();
                assert_eq!(span.root, first.root);
                assert_eq!(span.rank, position);
            }
            let query = signed_less_than(
                machine_variable(MachineIntegerType::Int32, variables[0]),
                machine_variable(MachineIntegerType::Int32, variables[4]),
            );
            assert_eq!(
                context.decide_from_variable_chain(query.producer_view()),
                Some(true)
            );
            assert_eq!(
                broken.decide_from_variable_chain(query.producer_view()),
                None
            );
        }
    }

    #[test]
    fn branching_orders_do_not_order_siblings() {
        let variable = |id| int32_variable(id);
        let context = PureFactContext::new()
            .assume_condition_field(signed_less_than(variable(1), variable(3)), true)
            .assume_condition_field(signed_less_than(variable(2), variable(3)), true);
        assert_eq!(
            context.decide_from_variable_chain(
                signed_less_than(variable(1), variable(2)).producer_view()
            ),
            None
        );
        assert_eq!(
            context.decide_from_variable_chain(
                signed_less_than(variable(2), variable(1)).producer_view()
            ),
            None
        );
    }
}

#[cfg(test)]
mod memory_tests {
    use super::*;
    use crate::kernel::test_terms::root_condition::*;
    use crate::kernel::test_terms::*;

    #[test]
    fn ordered_store_filter_keeps_only_disjoint_ranks_and_checks_wide_neighbors() {
        let variables = [
            Variable(931),
            Variable(117),
            Variable(813),
            Variable(219),
            Variable(719),
            Variable(321),
            Variable(619),
            Variable(423),
            Variable(519),
        ];
        let mut context = PureFactContext::new();
        for pair in variables.windows(2) {
            context = context.assume_condition_field(
                signed_less_than(
                    machine_variable(MachineIntegerType::Int32, pair[0]),
                    machine_variable(MachineIntegerType::Int32, pair[1]),
                ),
                true,
            );
        }
        for (index, variable) in variables.iter().enumerate() {
            context = context.assume_condition_field(
                int32_equal(
                    machine_variable(MachineIntegerType::Int32, *variable),
                    int32_literal(index as u32 + 1),
                ),
                true,
            );
        }
        let pointer = |variable, stride| {
            Address::new(AddressBase::from("ordered"), AddressOffset::constant(0))
                .offset_by_shared_elements(
                    crate::kernel::MachineOperandView::Shared(&machine_variable(
                        MachineIntegerType::Int32,
                        variable,
                    ))
                    .retain(MachineIntegerType::Int32),
                    stride,
                )
        };
        let mut memory = SymbolicMemory::new().with_block("ordered", 4096);
        for (index, variable) in variables.iter().enumerate() {
            memory = memory.store(pointer(*variable, 4), int32(index as u32));
        }
        for at in [0, 4, 8] {
            let address = pointer(variables[at], 4);
            let fast = memory.without_possible_aliasing_cells(&address, 4, &context);
            // Indexed skips can preserve more than the direct scalar
            // fallback, but a chunk that reaches the written rank may still
            // forget other cells. Check soundness without requiring complete
            // preservation from either path.
            assert!(fast.cells.get(&address).is_none());
            for (rank, variable) in variables.iter().enumerate() {
                let value = fast.cells.get(&pointer(*variable, 4));
                if let Some(value) = &value {
                    assert_ne!(rank, at, "the written cell must be forgotten");
                    assert_eq!(value, &int32(rank as u32));
                }
                if at == 0 && rank != at {
                    assert_eq!(
                        value,
                        Some(int32(rank as u32)),
                        "the wholly disjoint suffix is retained by its indexed skip"
                    );
                }
            }
        }
        let near = pointer(variables[3], 4);
        let wide = memory
            .without_possible_aliasing_cells(&near, 8, &context)
            .store(near.clone(), ProgramValue::uint64_literal(7));
        let after = wide.without_possible_aliasing_cells(&pointer(variables[4], 4), 4, &context);
        assert!(
            after.cells.get(&near).is_none(),
            "an eight-byte cell one index away may overlap"
        );
        let mixed = pointer(variables[0], 8);
        let mixed_memory = memory.store(mixed.clone(), int32(11));
        // The first index at stride eight and the second at stride four
        // both name byte eight. Distinct logical ranks do not separate them.
        let after =
            mixed_memory.without_possible_aliasing_cells(&pointer(variables[1], 4), 4, &context);
        assert!(
            after.cells.get(&mixed).is_none(),
            "mixed strides alias here"
        );
    }
}
