//! Local Euclidean remainder identities for machine integers. Every signed
//! identity carries nonnegative, non-wrapping guards; uint64 divisors are
//! checked at their full width.
use super::StoredConditionTerm;
use crate::kernel::MachineBinaryOp;
#[cfg(test)]
use crate::kernel::MachineCastSpelling;
use crate::kernel::{CompareRelation, MachineIntegerType};

impl crate::kernel::BooleanOperandView<'_> {
    /// In the nonnegative signed-word range, both signed and unsigned
    /// quotient/remainder results stay nonnegative and below the dividend.
    /// The divisor must be strictly positive; no zero/negative case is used.
    pub(crate) fn nonnegative_division_bound_guards(
        &self,
    ) -> Option<Vec<super::StoredConditionTerm>> {
        let view = crate::kernel::machine_integer::comparison::structural_comparison_field_view(
            *self, true,
        )?;
        view.nonnegative_division_bound_guards()
    }
}

impl crate::kernel::machine_integer::comparison::NativeComparisonView<'_> {
    pub(crate) fn nonnegative_division_bound_guards(
        &self,
    ) -> Option<Vec<super::StoredConditionTerm>> {
        use crate::kernel::MachineOperandView as V;
        use crate::kernel::machine_integer::Relation;
        if self.format != MachineIntegerType::Int32 || self.relation != Relation::LessEqual {
            return None;
        }
        let [left, right] = self
            .operands
            .each_ref()
            .map(|operand| operand.operand_view());
        let (result, upper) = if left.word32_constant() == Some(0) {
            (right, None)
        } else {
            (left, Some(right))
        };
        let cast_operands;
        let [n, d] = if let Some((_, _, operands)) = division_operands(result) {
            operands
        } else {
            use crate::kernel::MachineCastSpelling as Encoding;
            let (Encoding::Generic, source, destination, operand) = result.cast()? else {
                return None;
            };
            if source != MachineIntegerType::UInt32 || destination != MachineIntegerType::Int32 {
                return None;
            }
            let (format, _, operands) = division_operands(operand)?;
            if format != source {
                return None;
            }
            // The same prefix can occur in each successive division guard.
            // Keep checking casts compositional across those queries.
            cast_operands = operands.map(|operand| {
                crate::kernel::KernelTerm::retained_machine_operand(source, operand)
                    .checking_machine_cast_preserving_sign_pairs(source, destination)
            });
            cast_operands.each_ref().map(V::Shared)
        };
        let compare = StoredConditionTerm::signed_word32_comparison_views;
        let zero = crate::kernel::KernelTerm::int32_literal(0);
        let mut guards = vec![
            compare(CompareRelation::LessEqual, V::Shared(&zero), n),
            compare(CompareRelation::LessThan, V::Shared(&zero), d),
        ];
        if let Some(upper) = upper
            && !same_division_guard_operand(n, upper)
        {
            guards.push(compare(CompareRelation::LessEqual, n, upper));
        }
        Some(guards)
    }
}

fn same_division_guard_operand(
    left: crate::kernel::MachineOperandView<'_>,
    right: crate::kernel::MachineOperandView<'_>,
) -> bool {
    use crate::kernel::{KernelTermImport, MachineOperandView as V};
    if crate::kernel::machine_operand_syntax_cmp(left, right).is_eq() {
        return true;
    }
    match (left, right) {
        (V::Old(a), V::Old(b)) => a == b,
        (V::Shared(a), V::Shared(b)) => {
            a.with_machine_observation_type(MachineIntegerType::Int32)
                == b.with_machine_observation_type(MachineIntegerType::Int32)
        }
        (V::Shared(shared), V::Old(native)) | (V::Old(native), V::Shared(shared)) => {
            KernelTermImport::default()
                .machine_arithmetic(MachineIntegerType::Int32, native)
                .as_ref()
                == Some(&shared.with_machine_observation_type(MachineIntegerType::Int32))
        }
    }
}

fn division_operands(
    value: crate::kernel::MachineOperandView<'_>,
) -> Option<(
    MachineIntegerType,
    MachineBinaryOp,
    [crate::kernel::MachineOperandView<'_>; 2],
)> {
    value.binary().filter(|(format, op, _)| {
        matches!(
            format,
            MachineIntegerType::Int32 | MachineIntegerType::UInt32
        ) && matches!(op, MachineBinaryOp::Divide | MachineBinaryOp::Remainder)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::proof::term_rewrite::TermRewrite;
    use crate::kernel::test_terms::{
        binary, conditions, int32_literal, int32_var, legacy_cast, uint64_literal, uint64_var,
    };
    use crate::kernel::{KernelTerm, Variable};
    use std::collections::HashMap;

    #[test]
    fn division_bounds_use_the_signed_values_of_both_unsigned_operands() {
        use crate::kernel::{KernelTermExport, test_terms as t};
        use CompareRelation::{Equal, GreaterEqual, LessEqual, LessThan};
        use MachineIntegerType::{Int32, UInt16, UInt32};
        let _session = crate::kernel::VerificationSession::enter();
        let signed = |from, operand| {
            t::machine_cast_spelled(MachineCastSpelling::Generic, from, Int32, operand)
        };
        let field = |relation, left: &KernelTerm, right: &KernelTerm| {
            conditions::written_comparison(Int32, relation, [left, right])
        };
        let guards =
            |goal: StoredConditionTerm| goal.producer_view().nonnegative_division_bound_guards();
        let x = t::machine_variable(UInt32, Variable(990101));
        let y = t::machine_variable(UInt32, Variable(990102));
        let sum = binary(UInt32, MachineBinaryOp::Add, x, y);
        let small = t::machine_variable(UInt16, Variable(990104));
        let widened =
            t::machine_cast_spelled(MachineCastSpelling::Generic, UInt16, UInt32, small.clone());
        let denominator = binary(
            UInt32,
            MachineBinaryOp::Add,
            t::machine_variable(UInt32, Variable(990103)),
            KernelTerm::machine_word(UInt32, 1),
        );
        let d = signed(UInt32, denominator.clone());
        let zero = int32_literal(0);
        let upper = int32_literal(99);
        let exports = KernelTermExport::machine_export_count();
        for (n, reading) in [
            (sum.clone(), signed(UInt32, sum)),
            (widened, signed(UInt16, small)),
            (KernelTerm::machine_word(UInt32, 5), int32_literal(5)),
        ] {
            for op in [MachineBinaryOp::Divide, MachineBinaryOp::Remainder] {
                let quotient = binary(UInt32, op, n.clone(), denominator.clone());
                let result = signed(UInt32, quotient);
                let mut expected = vec![
                    conditions::signed_less_equal(zero.clone(), reading.clone()),
                    field(LessThan, &zero, &d),
                ];
                for goal in [
                    field(LessEqual, &zero, &result),
                    field(GreaterEqual, &result, &zero),
                    field(LessEqual, &result, &reading),
                ] {
                    assert_eq!(guards(goal).as_ref(), Some(&expected));
                }
                expected.push(conditions::signed_less_equal(
                    reading.clone(),
                    upper.clone(),
                ));
                assert_eq!(guards(field(LessEqual, &result, &upper)), Some(expected));
                for relation in [Equal, LessThan] {
                    assert!(guards(field(relation, &result, &upper)).is_none());
                }
                let wrong_format = binary(Int32, op, n.clone(), denominator.clone());
                let invalid = signed(UInt32, wrong_format.with_machine_observation_type(UInt32));
                assert!(guards(field(LessEqual, &zero, &invalid)).is_none());
            }
        }
        assert_eq!(exports, KernelTermExport::machine_export_count());
    }

    #[test]
    fn quotient_and_remainder_bounds_need_every_signed_range_guard() {
        let _session = crate::kernel::VerificationSession::enter();
        let n = int32_var(Variable(100));
        let d = int32_var(Variable(101));
        for result in [
            binary(
                MachineIntegerType::Int32,
                MachineBinaryOp::Divide,
                n.clone(),
                d.clone(),
            ),
            binary(
                MachineIntegerType::UInt32,
                MachineBinaryOp::Divide,
                n.clone(),
                d.clone(),
            ),
            binary(
                MachineIntegerType::Int32,
                MachineBinaryOp::Remainder,
                n.clone(),
                d.clone(),
            ),
            binary(
                MachineIntegerType::UInt32,
                MachineBinaryOp::Remainder,
                n.clone(),
                d.clone(),
            ),
        ] {
            for goal in [
                conditions::signed_less_equal(int32_literal(0), result.clone()),
                conditions::signed_less_equal(result, int32_literal(65535)),
            ] {
                let guards = goal
                    .producer_view()
                    .nonnegative_division_bound_guards()
                    .unwrap();
                let facts: HashMap<_, _> =
                    guards.iter().cloned().map(|guard| (guard, true)).collect();
                assert_eq!(
                    TermRewrite::for_decided_guards(&HashMap::new(), &facts)
                        .rewrite_written_field(&goal)
                        .operand_view()
                        .constant(),
                    Some(true)
                );
                for omitted in &guards {
                    let mut missing = facts.clone();
                    missing.remove(omitted);
                    assert_ne!(
                        TermRewrite::for_decided_guards(&HashMap::new(), &missing)
                            .rewrite_written_field(&goal)
                            .operand_view()
                            .constant(),
                        Some(true)
                    );
                    missing.insert(omitted.clone(), false);
                    assert_ne!(
                        TermRewrite::for_decided_guards(&HashMap::new(), &missing)
                            .rewrite_written_field(&goal)
                            .operand_view()
                            .constant(),
                        Some(true)
                    );
                }
            }
        }
    }

    fn rewrite_remainder(
        input: &KernelTerm,
        facts: &HashMap<StoredConditionTerm, bool>,
    ) -> KernelTerm {
        let premises = HashMap::new();
        let mut rewrite = TermRewrite::for_decided_guards(&premises, facts);
        let output = rewrite
            .shared_machine_operand(input)
            .expect("remainder rewrite");
        assert_eq!(rewrite.refusal(), None);
        output
    }

    #[test]
    fn remainder_rewrites_require_nonnegative_and_full_width_guards() {
        use MachineBinaryOp::{Remainder, Subtract};
        use MachineIntegerType::{Int32, UInt64};
        let _session = crate::kernel::VerificationSession::enter();
        let n = int32_var(Variable(100));
        let d = int32_literal(4);
        let input = binary(
            Int32,
            Remainder,
            binary(Int32, Subtract, n.clone(), d.clone()),
            d.clone(),
        );
        let guard = conditions::signed_less_equal(d.clone(), n.clone());
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        assert_eq!(rewrite_remainder(&input, &HashMap::new()), input);
        assert_eq!(
            rewrite_remainder(&input, &HashMap::from([(guard.clone(), false)])),
            input
        );
        assert_eq!(
            rewrite_remainder(&input, &HashMap::from([(guard, true)])),
            binary(Int32, Remainder, n.clone(), d)
        );

        let wide = uint64_var(Variable(100));
        let tail = binary(UInt64, Remainder, wide.clone(), uint64_literal(4));
        let complete = legacy_cast(
            MachineCastSpelling::UInt32From64,
            binary(UInt64, Subtract, wide.clone(), tail),
        );
        let input = binary(Int32, Remainder, complete, int32_literal(4));
        let guard = conditions::uint64_less_equal(wide, uint64_literal(i32::MAX as u64));
        assert_eq!(rewrite_remainder(&input, &HashMap::new()), input);
        assert_eq!(
            rewrite_remainder(&input, &HashMap::from([(guard, true)])),
            int32_literal(0)
        );

        for divisor in [0u32, u32::MAX] {
            let d = int32_literal(divisor);
            let input = binary(
                Int32,
                Remainder,
                binary(Int32, Subtract, n.clone(), d.clone()),
                d,
            );
            assert_eq!(rewrite_remainder(&input, &HashMap::new()), input);
        }
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
    }

    #[test]
    fn remainder_small_dividend_needs_both_signed_bounds() {
        let _session = crate::kernel::VerificationSession::enter();
        let n = int32_var(Variable(100));
        let input = binary(
            MachineIntegerType::Int32,
            MachineBinaryOp::Remainder,
            n.clone(),
            int32_literal(4),
        );
        let lower = conditions::signed_less_equal(int32_literal(0), n.clone());
        let upper = conditions::signed_less_than(n.clone(), int32_literal(4));
        for facts in [
            HashMap::new(),
            HashMap::from([(lower.clone(), true)]),
            HashMap::from([(upper.clone(), true)]),
        ] {
            assert_eq!(rewrite_remainder(&input, &facts), input);
        }
        assert_eq!(
            rewrite_remainder(&input, &HashMap::from([(lower, true), (upper, true)])),
            n
        );
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/kernel/primitives/remainder_rules/tests.rs");
    }
}
