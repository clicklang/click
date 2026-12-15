//! Existing unsigned order premises read from retained operand roots.
//! Each rule examines at most two operation levels; no context is searched.
use crate::kernel::machine_integer::{
    Relation,
    comparison::{NativeComparisonView, comparison_field_view, condition_for_operand_views},
};
use crate::kernel::{
    BooleanOperandView, CompareRelation as R, KernelTerm, MachineBinaryOp as Op,
    MachineIntegerType as T, MachineOperandView as V, StoredConditionTerm,
};

fn order(condition: BooleanOperandView<'_>) -> Option<NativeComparisonView<'_>> {
    // Native rules historically accept only these written directions.
    if matches!(
        condition.comparison(),
        Some((_, R::GreaterThan | R::GreaterEqual, _))
    ) {
        return None;
    }
    comparison_field_view(condition, true).filter(|view| {
        view.format == T::UInt64 && matches!(view.relation, Relation::Less | Relation::LessEqual)
    })
}

fn binary(operand: V<'_>, op: Op) -> Option<[V<'_>; 2]> {
    let (format, operation, operands) = operand.binary()?;
    (format == T::UInt64 && operation == op).then_some(operands)
}

fn same(a: V<'_>, b: V<'_>) -> bool {
    match (a, b) {
        (V::Old(a), V::Old(b)) => a == b,
        (V::Shared(a), V::Shared(b)) => a == b,
        (V::Shared(shared), V::Old(legacy)) | (V::Old(legacy), V::Shared(shared)) => {
            crate::kernel::KernelTermImport::default()
                .machine_arithmetic(T::UInt64, legacy)
                .as_ref()
                == Some(shared)
        }
    }
}

fn compare(relation: R, a: V<'_>, b: V<'_>) -> StoredConditionTerm {
    condition_for_operand_views(T::UInt64, relation, [a, b])
}

fn predecessor(operand: V<'_>) -> Option<V<'_>> {
    let [a, b] = binary(operand, Op::Add)?;
    if b.uint64_constant() == Some(1) {
        Some(a)
    } else if a.uint64_constant() == Some(1) {
        Some(b)
    } else {
        None
    }
}

impl BooleanOperandView<'_> {
    /// A sufficient premise for non-wrapping unsigned successor rules.
    pub(crate) fn uint64_successor_guard(&self) -> Option<StoredConditionTerm> {
        let view = order(*self)?;
        let [a, b] = view
            .operands
            .each_ref()
            .map(|operand| operand.operand_view());
        if predecessor(b).is_some_and(|previous| same(previous, a)) {
            return Some(compare(
                R::LessEqual,
                a,
                V::Shared(&KernelTerm::machine_word(
                    T::UInt64,
                    u128::from(u64::MAX - 1),
                )),
            ));
        }
        if view.relation == Relation::LessEqual {
            return Some(compare(R::LessThan, predecessor(a)?, b));
        }
        let [n, next] = binary(a, Op::Subtract)?;
        let [other_n, old] = binary(b, Op::Subtract)?;
        (same(n, other_n) && predecessor(next).is_some_and(|p| same(p, old)))
            .then(|| compare(R::LessThan, old, n))
    }

    /// Sufficient non-wrapping bounds for an unsigned slice remainder length.
    pub(crate) fn uint64_subtraction_guard(&self) -> Option<StoredConditionTerm> {
        let view = order(*self)?;
        let [a, b] = view
            .operands
            .each_ref()
            .map(|operand| operand.operand_view());
        if view.relation == Relation::Less && a.uint64_constant() == Some(0) {
            let [length, midpoint] = binary(b, Op::Subtract)?;
            return Some(compare(R::LessThan, midpoint, length));
        }
        let [length, midpoint] = binary(a, Op::Subtract)?;
        (same(length, b)
            && (view.relation == Relation::LessEqual
                || midpoint.uint64_constant().is_some_and(|c| c >= 1)))
        .then(|| compare(R::LessEqual, midpoint, length))
    }

    pub(crate) fn uint64_remainder_bound_guard(&self) -> Option<StoredConditionTerm> {
        let view = order(*self)?;
        let [a, b] = view
            .operands
            .each_ref()
            .map(|operand| operand.operand_view());
        let [n, d] = binary(a, Op::Remainder)?;
        ((view.relation == Relation::LessEqual && same(n, b))
            || (view.relation == Relation::Less && same(d, b)))
        .then(|| {
            compare(
                R::LessThan,
                V::Shared(&KernelTerm::machine_word(T::UInt64, 0)),
                d,
            )
        })
    }

    /// `(n - k) <= upper` follows from `k <= n <= upper`.
    pub(crate) fn uint64_subtraction_upper_bound_guards(&self) -> Option<Vec<StoredConditionTerm>> {
        let view = order(*self)?;
        if view.relation != Relation::LessEqual {
            return None;
        }
        let [difference, upper] = view
            .operands
            .each_ref()
            .map(|operand| operand.operand_view());
        let [length, removed] = binary(difference, Op::Subtract)?;
        if same(length, upper) {
            return None;
        }
        Some(vec![
            compare(R::LessEqual, removed, length),
            compare(R::LessEqual, length, upper),
        ])
    }

    /// Restore at most the removed amount under the same three native premises.
    pub(crate) fn uint64_partial_restoration_upper_bound_guards(
        &self,
    ) -> Option<Vec<StoredConditionTerm>> {
        let view = order(*self)?;
        if view.relation != Relation::LessEqual {
            return None;
        }
        let [sum, upper] = view
            .operands
            .each_ref()
            .map(|operand| operand.operand_view());
        let [left, right] = binary(sum, Op::Add)?;
        let ([whole, removed], restored) = if let Some(parts) = binary(left, Op::Subtract) {
            (parts, right)
        } else {
            (binary(right, Op::Subtract)?, left)
        };
        Some(vec![
            compare(R::LessEqual, removed, whole),
            compare(R::LessEqual, restored, removed),
            compare(R::LessEqual, whole, upper),
        ])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::kernel::{IntegerTerm, KernelTermExport, SharedMachineIntegerTerm, Variable};

    fn guards(c: BooleanOperandView<'_>) -> Vec<Option<Vec<StoredConditionTerm>>> {
        vec![
            c.uint64_successor_guard().map(|g| vec![g]),
            c.uint64_subtraction_guard().map(|g| vec![g]),
            c.uint64_remainder_bound_guard().map(|g| vec![g]),
            c.uint64_subtraction_upper_bound_guards(),
            c.uint64_partial_restoration_upper_bound_guards(),
        ]
    }

    #[test]
    fn shared_wide_guards_preserve_native_premises_and_refusals() {
        let _session = crate::kernel::VerificationSession::enter();
        use crate::kernel::test_terms::{uint64_binary, uint64_literal as word, uint64_var};
        let var = |id| uint64_var(Variable(id));
        let n = uint64_binary(Op::Add, var(998121), var(998124));
        let k = uint64_binary(Op::Add, var(998122), var(998125));
        let r = var(998123);
        let next = uint64_binary(Op::Add, k.clone(), word(1));
        let difference = uint64_binary(Op::Subtract, n.clone(), k.clone());
        let remainder = uint64_binary(Op::Remainder, n.clone(), k.clone());
        let lt = |a: &KernelTerm, b: &KernelTerm| compare(R::LessThan, V::Shared(a), V::Shared(b));
        let le = |a: &KernelTerm, b: &KernelTerm| compare(R::LessEqual, V::Shared(a), V::Shared(b));
        // Each relation specifies the only applicable guard and all its premises.
        // None means that every guard must refuse.
        let cases = [
            (
                k.clone(),
                next.clone(),
                Some((0, vec![le(&k, &word(u64::MAX - 1))])),
                Some((0, vec![le(&k, &word(u64::MAX - 1))])),
            ),
            (next.clone(), n.clone(), None, Some((0, vec![lt(&k, &n)]))),
            (
                uint64_binary(Op::Subtract, n.clone(), next.clone()),
                difference.clone(),
                Some((0, vec![lt(&k, &n)])),
                Some((3, vec![le(&next, &n), le(&n, &difference)])),
            ),
            (
                word(0),
                difference.clone(),
                Some((1, vec![lt(&k, &n)])),
                None,
            ),
            (
                difference.clone(),
                n.clone(),
                None,
                Some((1, vec![le(&k, &n)])),
            ),
            (
                uint64_binary(Op::Subtract, n.clone(), word(2)),
                n.clone(),
                Some((1, vec![le(&word(2), &n)])),
                Some((1, vec![le(&word(2), &n)])),
            ),
            (
                remainder.clone(),
                n.clone(),
                None,
                Some((2, vec![lt(&word(0), &k)])),
            ),
            (
                remainder,
                k.clone(),
                Some((2, vec![lt(&word(0), &k)])),
                None,
            ),
            (
                difference.clone(),
                r.clone(),
                None,
                Some((3, vec![le(&k, &n), le(&n, &r)])),
            ),
            (
                uint64_binary(Op::Add, difference.clone(), k.clone()),
                r.clone(),
                None,
                Some((4, vec![le(&k, &n), le(&k, &k), le(&n, &r)])),
            ),
            (
                uint64_binary(Op::Add, r.clone(), difference),
                n.clone(),
                None,
                Some((4, vec![le(&k, &n), le(&r, &k), le(&n, &n)])),
            ),
            (n.clone(), r.clone(), None, None),
        ];
        for (a, b, strict, inclusive) in cases {
            for (relation, rule) in [(R::LessThan, strict), (R::LessEqual, inclusive)] {
                let mut expected = vec![None; 5];
                if let Some((index, premises)) = rule {
                    expected[index] = Some(premises);
                }
                let native = StoredConditionTerm::from_written_machine_comparison(
                    T::UInt64,
                    relation,
                    [V::Shared(&a), V::Shared(&b)],
                );
                assert_eq!(guards(native.producer_view()), expected, "{native:?}");
                let a = SharedMachineIntegerTerm::from_shared(T::UInt64, a.clone()).unwrap();
                let b = SharedMachineIntegerTerm::from_shared(T::UInt64, b.clone()).unwrap();
                let op = match relation {
                    R::LessThan => crate::kernel::IntegerComparisonOperator::LessThan,
                    _ => crate::kernel::IntegerComparisonOperator::LessEqual,
                };
                let observed = op.condition(
                    IntegerTerm::Machine(a.clone()),
                    IntegerTerm::Machine(b.clone()),
                );
                let exports = KernelTermExport::machine_export_count();
                assert_eq!(guards(observed.producer_view()), expected, "{observed:?}");
                // Arithmetic operands must remain shared through guard selection.
                for operand in [&a, &b] {
                    assert!(
                        operand.operand_view().binary().is_none() || !operand.has_boxed_operand(),
                        "cached arithmetic operand for {native:?}"
                    );
                }
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
        let reversed = StoredConditionTerm::from_written_machine_comparison(
            T::UInt64,
            R::GreaterEqual,
            [V::Shared(&n), V::Shared(&k)],
        );
        assert!(guards(reversed.producer_view()).iter().all(Option::is_none));
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/primitives/wide_order_guards/tests.rs");
}
