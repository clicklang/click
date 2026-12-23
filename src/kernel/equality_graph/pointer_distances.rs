//! Stated pointer distances, `defined(left - right)`, indexed by the ordered
//! pair of the two pointers' numeric address classes. The index grants no
//! order and no equality: a caller asks for one pair and gets the statement.
use super::*;
use std::sync::Arc;

/// The ordered application `address(left) <u address(right)`, used only as a
/// congruent key for the pair. It is never admitted as true or false.
fn pair_key(left: &Address, right: &Address) -> StoredConditionTerm {
    let words = [left, right].map(crate::kernel::KernelTerm::integer_pointer_word);
    StoredConditionTerm::unsigned_word64_order_views(
        CompareRelation::LessThan,
        MachineOperandView::Shared(&words[0]),
        MachineOperandView::Shared(&words[1]),
    )
}

impl EqualityGraph {
    pub(super) fn adjust_pointer_distance_source(
        &self,
        source: &Arc<dyn terms::PointerFactSource>,
        insert: bool,
    ) -> bool {
        let Some((left, right)) =
            crate::kernel::assumptions::pointer_distance_pointers(source.proposition())
        else {
            return false;
        };
        let pair = [left.address(), right.address()];
        let mut state = self.state.lock().expect("equality graph");
        self.register_logical_read_values(&mut state, pair);
        for pointer in pair {
            state.register_pointer_address(pointer);
        }
        let identity = Arc::as_ptr(source) as *const () as usize;
        let order = if insert {
            state.pointer_fact_inputs.insert(identity, source.clone())
        } else {
            let Some(order) = state.pointer_fact_inputs.remove(&identity) else {
                return true;
            };
            order
        };
        let key = pair_key(pair[0], pair[1]);
        if let Some((format, relation, operands)) = key.producer_view().comparison() {
            let node = state
                .terms
                .machine_comparison_node(format, relation, operands);
            state.terms.adjust_pointer_fact(
                node,
                terms::PointerFactKey::PointerDistance,
                (false, order),
                source,
                insert,
            );
        }
        true
    }

    /// Whether `defined(left - right)` is stated for pointers equal to these,
    /// in this order.
    pub(in crate::kernel) fn states_pointer_distance(
        &self,
        left: &Address,
        right: &Address,
    ) -> bool {
        let key = pair_key(left, right);
        let Some((format, relation, operands)) = key.producer_view().comparison() else {
            return false;
        };
        let mut state = self.state.lock().expect("equality graph");
        self.register_expression_operands(&mut state, operands, [], []);
        let node = state
            .terms
            .machine_comparison_node(format, relation, operands);
        !state
            .terms
            .pointer_facts(node, &terms::PointerFactKey::PointerDistance)
            .is_empty()
    }
}
