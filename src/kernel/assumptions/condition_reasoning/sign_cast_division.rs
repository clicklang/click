//! Rule C: σ of a 32-bit quotient or remainder is the quotient or remainder
//! at the other signedness of σ of its operands, on nonnegative operands.
//!
//! σ, the 32-bit sign cast, is a node of its own ("Every format its own
//! nodes", step 4b). For a dividend `A` and a divisor `B` read at one
//! signedness, with `0 <= A < 2^31` and `0 < B < 2^31`, both readings of
//! each operand are the same number, and truncating and unsigned division
//! agree on it, as do the remainders; the result lies in `[0, A]`, which
//! both formats hold, so σ of it is the same number too:
//!
//! - `(a / b) as int32 == (a as int32) / (b as int32)` for `uint32` `a`,
//!   `b` whose `int32` readings are `0 <= a as int32` and `0 < b as int32`;
//! - `(x / y) as uint32 == (x as uint32) / (y as uint32)` for `int32` `x`,
//!   `y` with `0 <= x` and `0 < y`;
//!
//! and the same for `%`. The divisor must be positive, not only
//! nonnegative: a quotient by zero is not folded, and its value is not
//! related across the two signednesses.
//!
//! [`PureFactContext::decide_by_sign_cast_division`] answers a 32-bit
//! comparison one of whose sides is σ of a quotient or remainder by
//! deciding the comparison with that side read at the other signedness:
//! a match on each side's root, two sign decisions per side, and one
//! decision of the rewritten comparison, with the rule off inside them, as
//! the sign-bit rule is (`sign_bit.rs`). Assuming such a comparison also
//! files its reading, as the sign-bit rule files its equivalent. No other
//! fact is visited.

use super::*;
use crate::kernel::MachineBinaryOp as Op;
use crate::kernel::MachineCastSpelling;
use crate::kernel::MachineIntegerType as Ty;
use crate::kernel::machine_integer::{
    Relation,
    comparison::{
        ComparisonOperand, NativeComparisonView, condition_for_operand_views,
        structural_comparison_field_view,
    },
};
use crate::kernel::{MachineOperandView as View, SharedMachineIntegerTerm};

thread_local! {
    static DECIDING_SIGN_CAST_DIVISION: std::cell::Cell<bool> =
        const { std::cell::Cell::new(false) };
}

/// Marks a rule-C decision in progress, so the decisions it makes do not
/// apply the rule again.
struct Deciding(bool);

impl Deciding {
    fn enter() -> Self {
        Self(DECIDING_SIGN_CAST_DIVISION.with(|deciding| deciding.replace(true)))
    }
}

impl Drop for Deciding {
    fn drop(&mut self) {
        DECIDING_SIGN_CAST_DIVISION.with(|deciding| deciding.set(self.0));
    }
}

/// The other 32-bit signedness.
fn other(format: Ty) -> Ty {
    if format == Ty::Int32 {
        Ty::UInt32
    } else {
        Ty::Int32
    }
}

fn comparison<'a>(
    condition: impl Into<BooleanOperandView<'a>>,
) -> Option<NativeComparisonView<'a>> {
    let view = structural_comparison_field_view(condition.into(), true)?;
    matches!(view.format, Ty::Int32 | Ty::UInt32).then_some(view)
}

fn division_operands(term: View<'_>) -> Option<(Ty, Op, [View<'_>; 2])> {
    let (MachineCastSpelling::Generic, source, destination, operand) = term.cast()? else {
        return None;
    };
    if !crate::kernel::is_sign_cast32(source, destination) {
        return None;
    }
    let (format, op, operands) = operand.binary()?;
    (format == source && matches!(op, Op::Divide | Op::Remainder)).then_some((source, op, operands))
}

fn cast_operand(source: Ty, destination: Ty, value: View<'_>) -> ComparisonOperand<'static> {
    ComparisonOperand::Observation(value.retain(source).checking_cast_operand(destination))
}

/// `left op right` at the 32-bit `format`: folded when both sides are
/// literals, the dividend itself for a divisor of one, and otherwise the
/// retained division of the two operands.
fn division_at_views(format: Ty, op: Op, operands: [View<'_>; 2]) -> ComparisonOperand<'static> {
    use crate::kernel::KernelTerm;
    let literal = |operand: View<'_>| {
        operand
            .written_word32()
            .map(|bits| KernelTerm::machine_word(format, u128::from(bits)))
    };
    let observation = |root: KernelTerm| {
        ComparisonOperand::Observation(
            SharedMachineIntegerTerm::from_shared(format, root).expect("shared division operands"),
        )
    };
    let literals = operands.map(literal);
    if let [Some(left), Some(right)] = &literals
        && let Some(folded) = KernelTerm::literal_machine_binary(format, op, left, right)
    {
        return observation(folded);
    }
    if op == Op::Divide && operands[1].written_word32() == Some(1) {
        return match &literals[0] {
            Some(term) => observation(term.clone()),
            None => ComparisonOperand::Observation(operands[0].retain(format)),
        };
    }
    let roots = [0, 1].map(|index| match (&literals[index], operands[index]) {
        (Some(literal), _) => literal.clone(),
        (None, View::Shared(root)) => root.with_machine_observation_type(format),
        (None, operand) => KernelTerm::retained_machine_operand(format, operand),
    });
    observation(KernelTerm::machine_binary_shared(format, op, roots))
}

impl BooleanOperandView<'_> {
    /// Whether this is a 32-bit comparison with a side that is σ of a
    /// quotient or remainder, which rule C reads. One match on the root and
    /// each side.
    pub(crate) fn names_sign_cast_division(self) -> bool {
        comparison(self).is_some_and(|view| {
            view.operands
                .iter()
                .any(|operand| division_operands(operand.operand_view()).is_some())
        })
    }
}

impl PureFactContext {
    /// Rule C (module docs): `condition` decided with each side that is σ
    /// of a quotient or remainder read at the other signedness, when its
    /// operands are known nonnegative and its divisor positive. `None` when
    /// no side is one, an operand's sign is not decided, or the rewritten
    /// comparison is undecided.
    pub(super) fn decide_by_sign_cast_division<'a>(
        &self,
        condition: impl Into<BooleanOperandView<'a>>,
    ) -> Option<bool> {
        let rewritten = self.sign_cast_division_equivalent(condition)?;
        let _deciding = Deciding::enter();
        self.decide_boolean_operand(rewritten.producer_view())
    }

    /// `condition` with each side that is σ of a quotient or remainder read
    /// at the other signedness (rule C), when this context decides its
    /// operands' signs; `None` when no side is read. Assuming a condition
    /// also files this reading, as the sign-bit rule files its equivalent,
    /// so a fact and its reading meet in every index.
    pub(in crate::kernel::assumptions) fn sign_cast_division_equivalent<'a>(
        &self,
        condition: impl Into<BooleanOperandView<'a>>,
    ) -> Option<StoredConditionTerm> {
        if DECIDING_SIGN_CAST_DIVISION.with(std::cell::Cell::get) {
            return None;
        }
        let condition = condition.into();
        let mut view = comparison(condition)?;
        // Keep native written directions, including greater-than spellings.
        use crate::kernel::IntegerComparisonOperator as Op;
        let written_relation = condition
            .comparison()
            .map(|(_, relation, _)| relation)
            .or_else(|| match condition.integer_comparison_operator()? {
                Op::GreaterThan => Some(CompareRelation::GreaterThan),
                Op::GreaterEqual => Some(CompareRelation::GreaterEqual),
                _ => None,
            });
        let relation = match written_relation {
            Some(relation @ (CompareRelation::GreaterThan | CompareRelation::GreaterEqual)) => {
                view.operands.swap(0, 1);
                relation
            }
            _ => match view.relation {
                Relation::Equal | Relation::NotEqual => CompareRelation::Equal,
                Relation::Less => CompareRelation::LessThan,
                Relation::LessEqual => CompareRelation::LessEqual,
            },
        };
        let operands = view
            .operands
            .each_ref()
            .map(ComparisonOperand::operand_view);
        if !operands
            .iter()
            .any(|operand| division_operands(*operand).is_some())
        {
            return None;
        }
        let _deciding = Deciding::enter();
        let [left, right] = operands.map(|operand| self.sign_cast_division_reading(operand));
        if left.is_none() && right.is_none() {
            return None;
        }
        let retain = |operand| match operand {
            View::Old(term) => ComparisonOperand::Owned(term.clone()),
            View::Shared(_) => ComparisonOperand::Observation(operand.retain(view.format)),
        };
        let results = [
            left.unwrap_or_else(|| retain(operands[0])),
            right.unwrap_or_else(|| retain(operands[1])),
        ];
        let operands = results.each_ref().map(ComparisonOperand::operand_view);
        if view.relation == Relation::NotEqual {
            return Some(
                crate::kernel::IntegerComparisonOperator::NotEqual.condition(
                    operands[0].observe(view.format)?,
                    operands[1].observe(view.format)?,
                ),
            );
        }
        Some(condition_for_operand_views(view.format, relation, operands))
    }

    /// σ of a quotient or remainder `term` read at the other signedness:
    /// the operator there over σ of its operands, when this context decides
    /// the dividend's `int32` reading nonnegative and the divisor's
    /// positive. `None` otherwise.
    fn sign_cast_division_reading(&self, term: View<'_>) -> Option<ComparisonOperand<'static>> {
        let (source, op, operands) = division_operands(term)?;
        let destination = other(source);
        let casted = operands.map(|operand| cast_operand(source, destination, operand));
        let signed = if source == Ty::Int32 {
            operands
        } else {
            casted.each_ref().map(ComparisonOperand::operand_view)
        };
        let zero = crate::kernel::KernelTerm::machine_word(Ty::Int32, 0);
        if self.decide_boolean_operand(
            condition_for_operand_views(
                Ty::Int32,
                CompareRelation::LessEqual,
                [View::Shared(&zero), signed[0]],
            )
            .producer_view(),
        ) != Some(true)
            || self.decide_boolean_operand(
                condition_for_operand_views(
                    Ty::Int32,
                    CompareRelation::LessThan,
                    [View::Shared(&zero), signed[1]],
                )
                .producer_view(),
            ) != Some(true)
        {
            return None;
        }
        Some(division_at_views(
            destination,
            op,
            casted.each_ref().map(ComparisonOperand::operand_view),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{
        KernelTerm, KernelTermExport, KernelType, MachineCastSpelling as Encoding, Variable,
    };

    fn var(format: Ty, id: u64) -> KernelTerm {
        KernelTerm::variable(KernelType::Program(format.program_type()), Variable(id))
    }

    fn word(format: Ty, bits: u32) -> KernelTerm {
        KernelTerm::machine_word(format, u128::from(bits))
    }

    fn sigma(source: Ty, value: &KernelTerm) -> KernelTerm {
        KernelTerm::machine_cast_shared(Encoding::Generic, source, other(source), value.clone())
    }

    fn division(format: Ty, op: Op, left: &KernelTerm, right: &KernelTerm) -> KernelTerm {
        KernelTerm::machine_binary_shared(format, op, [left.clone(), right.clone()])
    }

    fn compare(
        format: Ty,
        relation: CompareRelation,
        left: &KernelTerm,
        right: &KernelTerm,
    ) -> StoredConditionTerm {
        StoredConditionTerm::word32_compare_views(
            format,
            relation,
            [View::Shared(left), View::Shared(right)],
        )
    }

    fn signed_nonnegative(value: &KernelTerm) -> StoredConditionTerm {
        compare(
            Ty::Int32,
            CompareRelation::LessEqual,
            &word(Ty::Int32, 0),
            value,
        )
    }

    fn signed_positive(value: &KernelTerm) -> StoredConditionTerm {
        compare(
            Ty::Int32,
            CompareRelation::LessThan,
            &word(Ty::Int32, 0),
            value,
        )
    }

    /// The native rule gave an equivalent exactly when the context held both
    /// operand guards: a comparison at the other signedness of the division
    /// of the operands' sign casts.
    #[test]
    fn shared_sign_division_readings_preserve_guards_directions_and_sources() {
        let _session = crate::kernel::VerificationSession::enter();
        for source in [Ty::Int32, Ty::UInt32] {
            let format = other(source);
            for op in [Op::Divide, Op::Remainder] {
                let n = KernelTerm::machine_binary_shared(
                    source,
                    Op::Add,
                    [var(source, 189101), var(source, 189102)],
                );
                let d = var(source, 189103);
                let (signed_n, signed_d) = if source == Ty::Int32 {
                    (n.clone(), d.clone())
                } else {
                    (sigma(source, &n), sigma(source, &d))
                };
                for (nonnegative, positive) in [(true, true), (false, true), (true, false)] {
                    let sources = [
                        Proposition::condition_is(signed_nonnegative(&signed_n), nonnegative),
                        Proposition::condition_is(signed_positive(&signed_d), positive),
                    ];
                    let context = PureFactContext::new()
                        .assume_proposition(sources[0].clone())
                        .assume_proposition(sources[1].clone());
                    let left = sigma(source, &division(source, op, &n, &d));
                    let right = var(format, 189104);
                    for relation in [
                        CompareRelation::Equal,
                        CompareRelation::LessThan,
                        CompareRelation::LessEqual,
                        CompareRelation::GreaterThan,
                        CompareRelation::GreaterEqual,
                    ] {
                        let shared = condition_for_operand_views(
                            format,
                            relation,
                            [View::Shared(&left), View::Shared(&right)],
                        );
                        assert!(shared.producer_view().names_sign_cast_division());
                        let exports = KernelTermExport::machine_export_count();
                        let (actual, used) = collect_consulted_premises(|| {
                            capture_implicit_consulted_premises(|| {
                                context.sign_cast_division_equivalent(shared.producer_view())
                            })
                        });
                        assert_eq!(KernelTermExport::machine_export_count(), exports);
                        assert_eq!(actual.is_some(), nonnegative && positive, "{relation:?}");
                        let Some(actual) = actual else {
                            continue;
                        };
                        let view = comparison(actual.producer_view()).expect("comparison");
                        assert_eq!(view.format, format);
                        let [left, right_side] = view
                            .operands
                            .each_ref()
                            .map(ComparisonOperand::operand_view);
                        let divides = |side: View<'_>| {
                            side.binary().is_some_and(|(side_format, side_op, _)| {
                                side_format == format && side_op == op
                            })
                        };
                        assert!(
                            (divides(left)
                                && right_side.same_predicate_operand(View::Shared(&right)))
                                || (divides(right_side)
                                    && left.same_predicate_operand(View::Shared(&right))),
                            "{actual:?}"
                        );
                        assert!(
                            used.iter()
                                .all(|source| context.contains_assumed_exact(source)),
                            "{used:?}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn fresh_shared_sign_division_uses_structural_mask_bounds_without_export() {
        let _session = crate::kernel::VerificationSession::enter();
        let x = var(Ty::UInt32, 189113);
        let prefix = KernelTerm::machine_binary_shared(Ty::UInt32, Op::Add, [x.clone(), x]);
        let n = KernelTerm::machine_binary_shared(
            Ty::UInt32,
            Op::BitwiseAnd,
            [prefix, word(Ty::UInt32, 255)],
        );
        let q = division(Ty::UInt32, Op::Divide, &n, &word(Ty::UInt32, 2));
        let left = sigma(Ty::UInt32, &q);
        let right = division(
            Ty::Int32,
            Op::Divide,
            &sigma(Ty::UInt32, &n),
            &word(Ty::Int32, 2),
        );
        let query = crate::kernel::IntegerComparisonOperator::NotEqual.condition(
            View::Shared(&left).observe(Ty::Int32).unwrap(),
            View::Shared(&right).observe(Ty::Int32).unwrap(),
        );
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            PureFactContext::new().decide_by_sign_cast_division(query.producer_view()),
            Some(false)
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn shared_sign_division_disequality_keeps_its_polarity() {
        let _session = crate::kernel::VerificationSession::enter();
        let (n, d) = (var(Ty::UInt32, 189115), var(Ty::UInt32, 189116));
        let context = PureFactContext::new()
            .assume_condition_field(signed_nonnegative(&sigma(Ty::UInt32, &n)), true)
            .assume_condition_field(signed_positive(&sigma(Ty::UInt32, &d)), true);
        let left = sigma(Ty::UInt32, &division(Ty::UInt32, Op::Divide, &n, &d));
        let right = division(
            Ty::Int32,
            Op::Divide,
            &sigma(Ty::UInt32, &n),
            &sigma(Ty::UInt32, &d),
        );
        let query = crate::kernel::IntegerComparisonOperator::NotEqual.condition(
            View::Shared(&left).observe(Ty::Int32).unwrap(),
            View::Shared(&right).observe(Ty::Int32).unwrap(),
        );
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            context.decide_by_sign_cast_division(query.producer_view()),
            Some(false)
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    /// Expected values are the native folding constructor's answers: two
    /// literals fold, a literal divisor of one leaves the dividend, and every
    /// other pair, including a zero divisor or a written sum, stays a division.
    #[test]
    fn shared_division_constructors_keep_literal_folding_and_format() {
        let _session = crate::kernel::VerificationSession::enter();
        #[derive(Clone, Copy)]
        enum Expected {
            Division,
            Dividend,
            Word(u32),
        }
        use Expected::{Dividend, Division, Word};
        for format in [Ty::Int32, Ty::UInt32] {
            let x = var(format, 189111);
            let sum = |a, b| {
                KernelTerm::machine_binary_shared(
                    format,
                    Op::Add,
                    [word(format, a), word(format, b)],
                )
            };
            let cases = [
                ((x.clone(), word(format, 1)), [Dividend, Division]),
                ((word(format, 7), word(Ty::UInt32, 2)), [Word(3), Word(1)]),
                ((word(format, 7), word(format, 0)), [Division, Division]),
                ((x.clone(), var(format, 189112)), [Division, Division]),
                ((sum(1, 1), word(format, 2)), [Division, Division]),
                ((x.clone(), sum(0, 1)), [Division, Division]),
            ];
            for (index, op) in [Op::Divide, Op::Remainder].into_iter().enumerate() {
                for ((left, right), expected) in &cases {
                    let exports = KernelTermExport::machine_export_count();
                    let actual =
                        division_at_views(format, op, [View::Shared(left), View::Shared(right)]);
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                    let view = actual.operand_view();
                    let matches = match expected[index] {
                        Division => view.binary().is_some_and(|(actual_format, actual_op, _)| {
                            actual_format == format && actual_op == op
                        }),
                        Dividend => view.same_predicate_operand(View::Shared(left)),
                        Word(bits) => view.written_word32() == Some(bits),
                    };
                    assert!(matches, "{format:?} {op:?} {left:?} {right:?}");
                }
            }
        }
    }

    /// A bound on σ(x) is a bound on `x`'s bits: `0 < d as int32` excludes
    /// `d == 0u32` (the difference graph's σ link, rule K6's identity).
    #[test]
    fn a_bound_on_a_sign_cast_bounds_its_operand() {
        let _session = crate::kernel::VerificationSession::enter();
        let d = var(Ty::UInt32, 189_001);
        let context = PureFactContext::new()
            .assume_condition_field(signed_positive(&sigma(Ty::UInt32, &d)), true);
        assert_eq!(
            context.decide_boolean_operand(
                compare(Ty::UInt32, CompareRelation::Equal, &d, &word(Ty::UInt32, 0))
                    .producer_view()
            ),
            Some(false)
        );
        assert_eq!(
            context.decide_boolean_operand(
                compare(
                    Ty::UInt32,
                    CompareRelation::LessEqual,
                    &d,
                    &word(Ty::UInt32, i32::MAX as u32)
                )
                .producer_view()
            ),
            Some(true)
        );
    }

    /// Rule C in both directions, for `/` and `%`: σ of the quotient is the
    /// quotient at the other signedness of σ of the operands, on a
    /// nonnegative dividend and a positive divisor.
    #[test]
    fn a_sign_cast_quotient_is_the_other_quotient_on_nonnegative_operands() {
        let _session = crate::kernel::VerificationSession::enter();
        for op in [Op::Divide, Op::Remainder] {
            for source in [Ty::UInt32, Ty::Int32] {
                let (n, d) = (var(source, 189_010), var(source, 189_011));
                let (signed_n, signed_d) = if source == Ty::Int32 {
                    (n.clone(), d.clone())
                } else {
                    (sigma(source, &n), sigma(source, &d))
                };
                let context = PureFactContext::new()
                    .assume_condition_field(signed_nonnegative(&signed_n), true)
                    .assume_condition_field(signed_positive(&signed_d), true);
                let cast = sigma(source, &division(source, op, &n, &d));
                let other_quotient =
                    division(other(source), op, &sigma(source, &n), &sigma(source, &d));
                let equality = compare(
                    other(source),
                    CompareRelation::Equal,
                    &cast,
                    &other_quotient,
                );
                assert_eq!(
                    context.decide_by_sign_cast_division(equality.producer_view()),
                    Some(true),
                    "{op:?} from {source:?}"
                );
            }
        }
    }

    /// Rule C needs the dividend known nonnegative: `u32::MAX / 2` is not
    /// `-1 / 2`.
    #[test]
    fn a_sign_cast_quotient_with_a_dividend_of_unknown_sign_is_not_read() {
        let _session = crate::kernel::VerificationSession::enter();
        let (n, d) = (var(Ty::UInt32, 189_020), var(Ty::UInt32, 189_021));
        let context = PureFactContext::new()
            .assume_condition_field(signed_positive(&sigma(Ty::UInt32, &d)), true);
        let equality = compare(
            Ty::Int32,
            CompareRelation::Equal,
            &sigma(Ty::UInt32, &division(Ty::UInt32, Op::Divide, &n, &d)),
            &division(
                Ty::Int32,
                Op::Divide,
                &sigma(Ty::UInt32, &n),
                &sigma(Ty::UInt32, &d),
            ),
        );
        assert_eq!(
            context.decide_by_sign_cast_division(equality.producer_view()),
            None
        );
    }
}

#[cfg(test)]
mod scaling_tests {
    include!(
        "../../../scaling_tests/kernel/assumptions/condition_reasoning/sign_cast_division/tests.rs"
    );
}
