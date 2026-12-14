//! Local Euclidean remainder identities for machine integers. Every signed
//! identity carries nonnegative, non-wrapping guards; uint64 divisors are
//! checked at their full width.
use super::{OldMachineTerm as B, StoredConditionTerm};
use crate::kernel::MachineBinaryOp;
#[cfg(test)]
use crate::kernel::binary_term;
use crate::kernel::{CompareRelation, MachineIntegerType};
#[cfg(test)]
use crate::kernel::{MachineCastSpelling, cast_term};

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
            cast_operands = operands.map(|operand| signed_division_guard_operand(operand));
            cast_operands.each_ref().map(DivisionGuardOperand::view)
        };
        let compare = StoredConditionTerm::signed_word32_comparison_views;
        let zero = B::constant(0);
        let mut guards = vec![
            compare(CompareRelation::LessEqual, V::Old(&zero), n),
            compare(CompareRelation::LessThan, V::Old(&zero), d),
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

enum DivisionGuardOperand {
    Native(B),
    Shared(crate::kernel::SharedMachineIntegerTerm),
}
impl DivisionGuardOperand {
    fn view(&self) -> crate::kernel::MachineOperandView<'_> {
        match self {
            Self::Native(value) => crate::kernel::MachineOperandView::Old(value),
            Self::Shared(value) => value.operand_view(),
        }
    }
}

// Preserve the native checking constructor's constant and cast-composition
// conventions. This is a checking premise, not a rewrite of a stored term.
fn signed_division_guard_operand(
    operand: crate::kernel::MachineOperandView<'_>,
) -> DivisionGuardOperand {
    use crate::kernel::MachineOperandView as V;
    use MachineIntegerType::{Int32, UInt32};
    match operand {
        V::Old(value) => DivisionGuardOperand::Native(B::sign_cast32(UInt32, Int32, value.clone())),
        V::Shared(root) if let Some(word @ B::Cast { .. }) = root.retained_machine_input() => {
            DivisionGuardOperand::Native(B::sign_cast32(UInt32, Int32, word.clone()))
        }
        V::Shared(_) => {
            DivisionGuardOperand::Shared(operand.retain(UInt32).checking_cast_operand(Int32))
        }
    }
}

// TODO(M5-delete): replace the last two written guard expectations.
#[cfg(test)]
impl B {
    pub(crate) fn guarded_remainder_rewrite(
        &self,
    ) -> Option<(Vec<super::StoredConditionTerm>, Self)> {
        match self {
            B::RetainedBinary {
                format: MachineIntegerType::UInt64,
                op: MachineBinaryOp::Remainder,
                left: _,
                right: d,
            } if d.uint64_as_const() == Some(1) => Some((Vec::new(), B::uint64_constant(0))),
            // `n - n % d` is a multiple of `d`: the difference does not wrap,
            // since a remainder is at most its dividend.
            B::RetainedBinary {
                format: MachineIntegerType::UInt64,
                op: MachineBinaryOp::Remainder,
                left: n,
                right: d,
            } if d.uint64_as_const().is_some_and(|d| d != 0)
                && matches!(
                    n.as_ref(),
                    B::RetainedBinary { format: MachineIntegerType::UInt64, op: MachineBinaryOp::Subtract, left: original, right: tail }
                        if matches!(
                            tail.as_ref(),
                            B::RetainedBinary { format: MachineIntegerType::UInt64, op: MachineBinaryOp::Remainder, left: tail_original, right: tail_d }
                                if tail_original == original && tail_d == d
                        )
                ) =>
            {
                Some((Vec::new(), B::uint64_constant(0)))
            }
            // `(n - d) % d` is `n % d` when `d <= n`, where the difference
            // does not wrap.
            B::RetainedBinary {
                format: MachineIntegerType::UInt64,
                op: MachineBinaryOp::Remainder,
                left: n,
                right: d,
            } if d.uint64_as_const().is_some_and(|d| d != 0)
                && matches!(n.as_ref(), B::RetainedBinary { format: MachineIntegerType::UInt64, op: MachineBinaryOp::Subtract, left: _, right: step } if step == d) =>
            {
                let B::RetainedBinary {
                    format: MachineIntegerType::UInt64,
                    op: MachineBinaryOp::Subtract,
                    left: original,
                    right: _,
                } = n.as_ref()
                else {
                    unreachable!("matched above")
                };
                Some((
                    vec![StoredConditionTerm::uint64_less_equal(
                        d.as_ref().clone(),
                        original.as_ref().clone(),
                    )],
                    B::uint64_remainder(original.as_ref().clone(), d.as_ref().clone()),
                ))
            }
            B::RetainedBinary {
                format: MachineIntegerType::UInt64,
                op: MachineBinaryOp::Remainder,
                left: n,
                right: d,
            } => Some((
                vec![StoredConditionTerm::uint64_less_than(
                    n.as_ref().clone(),
                    d.as_ref().clone(),
                )],
                n.as_ref().clone(),
            )),
            binary_term!(Int32, Remainder, _, d) if d.as_const() == Some(1) => {
                Some((Vec::new(), B::constant(0)))
            }
            binary_term!(Int32, Remainder, n, d) => {
                let k = d.as_const()? as i32;
                if k <= 0 {
                    return None;
                }
                // The low word is a word of no signedness; σ of it, `x as
                // uint32 as int32`, has its bits.
                let low = match n.as_ref() {
                    B::Cast {
                        spelling: MachineCastSpelling::Generic,
                        value,
                        from: MachineIntegerType::UInt32,
                        to: MachineIntegerType::Int32,
                    } => value.as_ref(),
                    n => n,
                };
                if let cast_term!(UInt32From64, wide) = low
                    && let B::RetainedBinary {
                        format: MachineIntegerType::UInt64,
                        op: MachineBinaryOp::Subtract,
                        left: original,
                        right: tail,
                    } = wide.as_ref()
                    && let B::RetainedBinary {
                        format: MachineIntegerType::UInt64,
                        op: MachineBinaryOp::Remainder,
                        left: other_original,
                        right: other_d,
                    } = tail.as_ref()
                    && original == other_original
                    && other_d.uint64_as_const() == Some(k as u64)
                {
                    return Some((
                        vec![StoredConditionTerm::uint64_less_equal(
                            original.as_ref().clone(),
                            B::uint64_constant(i32::MAX as u64),
                        )],
                        B::constant(0),
                    ));
                }
                if let binary_term!(Int32, Subtract, original, step) = n.as_ref()
                    && step == d
                {
                    return Some((
                        vec![StoredConditionTerm::signed_less_equal(
                            d.as_ref().clone(),
                            original.as_ref().clone(),
                        )],
                        B::remainder(original.as_ref().clone(), d.as_ref().clone()),
                    ));
                }
                Some((
                    vec![
                        StoredConditionTerm::signed_less_equal(B::constant(0), n.as_ref().clone()),
                        StoredConditionTerm::signed_less_than(
                            n.as_ref().clone(),
                            d.as_ref().clone(),
                        ),
                    ],
                    n.as_ref().clone(),
                ))
            }
            _ => None,
        }
    }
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
    fn shared_division_bounds_keep_native_guard_shapes_without_exports() {
        use crate::kernel::machine_integer::comparison::{
            condition_for_operand_views, structural_native_comparison_of_integer_observation,
        };
        use crate::kernel::{KernelTermExport, KernelTermImport, MachineOperandView as V};
        let _session = crate::kernel::VerificationSession::enter();
        let n = B::add(B::var(Variable(990101)), B::var(Variable(990102)));
        let d = B::add(B::var(Variable(990103)), B::constant(1));
        let narrow = B::machine_integer_cast(
            MachineIntegerType::UInt16,
            MachineIntegerType::UInt32,
            B::var(Variable(990104)),
        );
        for n in [n, narrow, B::constant(5)] {
            for format in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
                for op in [MachineBinaryOp::Divide, MachineBinaryOp::Remainder] {
                    let result = B::written_binary(format, op, n.clone(), d.clone());
                    let mut results = vec![result.clone()];
                    if format == MachineIntegerType::UInt32 {
                        results.push(B::sign_cast32(format, MachineIntegerType::Int32, result));
                    }
                    for result in results {
                        for (left, right) in [
                            (B::constant(0), result.clone()),
                            (result.clone(), n.clone()),
                            (result, B::constant(99)),
                        ] {
                            for relation in [
                                CompareRelation::LessEqual,
                                CompareRelation::GreaterEqual,
                                CompareRelation::LessThan,
                                CompareRelation::Equal,
                            ] {
                                let native = crate::kernel::StoredConditionTerm::machine_compare(
                                    MachineIntegerType::Int32,
                                    relation,
                                    [
                                        crate::kernel::MachineOperandView::Old(&left),
                                        crate::kernel::MachineOperandView::Old(&right),
                                    ],
                                );
                                let expected =
                                    native.producer_view().nonnegative_division_bound_guards();
                                let [a, b] = [&left, &right].map(|term| {
                                    KernelTermImport::default()
                                        .machine_arithmetic(MachineIntegerType::Int32, term)
                                        .unwrap()
                                });
                                let shared = condition_for_operand_views(
                                    MachineIntegerType::Int32,
                                    relation,
                                    [V::Shared(&a), V::Shared(&b)],
                                );
                                let exports = KernelTermExport::machine_export_count();
                                let actual =
                                    shared.producer_view().nonnegative_division_bound_guards();
                                assert_eq!(KernelTermExport::machine_export_count(), exports);
                                let actual = actual.map(|guards| {
                                    guards
                                        .into_iter()
                                        .map(|condition| {
                                            structural_native_comparison_of_integer_observation(
                                                condition.producer_view(),
                                                true,
                                            )
                                            .map(|(native, truth)| {
                                                assert!(truth);
                                                native
                                            })
                                            .unwrap_or(condition)
                                        })
                                        .collect::<Vec<_>>()
                                });
                                assert_eq!(actual, expected, "{native:?}");
                            }
                        }
                    }
                }
            }
        }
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
