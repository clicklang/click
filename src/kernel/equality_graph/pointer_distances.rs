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
            let width = left.program_type().pointee_width();
            for width in std::iter::once(None).chain(width.map(Some)) {
                state.terms.adjust_pointer_fact(
                    node,
                    terms::PointerFactKey::PointerDistance(width),
                    (false, order),
                    source,
                    insert,
                );
            }
        }
        true
    }

    /// The first statement `defined(p - q)` whose pointers equal these, in
    /// this order, with the spellings it was stated in. `width` asks for a
    /// statement about elements of that many bytes; `None` takes any.
    pub(in crate::kernel) fn stated_pointer_distance(
        &self,
        left: &Address,
        right: &Address,
        width: Option<u32>,
    ) -> Option<(Address, Address)> {
        let key = pair_key(left, right);
        let (format, relation, operands) = key.producer_view().comparison()?;
        let mut state = self.state.lock().expect("equality graph");
        self.register_expression_operands(&mut state, operands, [], []);
        let node = state
            .terms
            .machine_comparison_node(format, relation, operands);
        let bucket = state
            .terms
            .pointer_facts(node, &terms::PointerFactKey::PointerDistance(width));
        let (_, source) = bucket.get(&String::new())?.iter().next()?;
        let (left, right) =
            crate::kernel::assumptions::pointer_distance_pointers(source.proposition())?;
        Some((left.address().clone(), right.address().clone()))
    }
}
