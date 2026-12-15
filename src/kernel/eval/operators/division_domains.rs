//! Native signed division records its ordinary domain, not an opaque overflow
//! atom. The zero-divisor split has already happened on entry here.
use super::*;
use crate::kernel::execution_value::ExecutionValue;

/// The XOR with a literal is zero exactly when the other operand equals
/// that literal. A nonzero literal in an OR rules out zero directly.
pub(super) fn decide_zero(
    divisor: MachineOperandView<'_>,
    zero: &StoredConditionTerm,
    assumptions: &PureFactContext,
    facts: &ExecutionFacts,
) -> Option<bool> {
    if let Some((format, operator, [left, right])) = divisor.binary() {
        if bitwise_excludes(format, divisor, false, assumptions, facts) {
            return Some(false);
        }
        if operator == MachineBinaryOp::BitwiseXor {
            crate::instrumentation::record_deterministic_work(1);
            for (operand, literal) in [(left, right), (right, left)] {
                if literal.written_literal_bits().is_none() {
                    continue;
                }
                let equal =
                    condition_for_operand_views(format, CompareRelation::Equal, [operand, literal]);
                if let Some(value) = indexed_condition_value(assumptions, facts, &equal) {
                    return Some(value);
                }
            }
        }
    }
    decide_stored_with_facts(assumptions, facts, zero)
}

fn bitwise_excludes(
    format: MachineIntegerType,
    divisor: MachineOperandView<'_>,
    minus_one: bool,
    assumptions: &PureFactContext,
    facts: &ExecutionFacts,
) -> bool {
    crate::kernel::proof::arithmetic_special::bitwise_divisor_excludes(
        format,
        divisor,
        minus_one,
        |condition, truth| indexed_condition_value(assumptions, facts, &condition) == Some(truth),
    )
}

struct SignedDivision {
    format: MachineIntegerType,
    known: Option<bool>,
    safe: Proposition,
    exceptional: Proposition,
}

impl SignedDivision {
    fn check(
        format: MachineIntegerType,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
        assumptions: &PureFactContext,
        facts: &ExecutionFacts,
    ) -> Self {
        let [minimum, minus_one] =
            StoredConditionTerm::signed_division_exception_views(format, left, right);
        let safe = Proposition::Or(
            Box::new(Proposition::condition_is(minimum.clone(), false)),
            Box::new(Proposition::condition_is(minus_one.clone(), false)),
        );
        let exceptional = Proposition::And(
            Box::new(Proposition::condition_is(minimum.clone(), true)),
            Box::new(Proposition::condition_is(minus_one.clone(), true)),
        );
        let known = if assumptions.proves_exact(&safe) {
            Some(false)
        } else if assumptions.proves_exact(&exceptional) {
            Some(true)
        } else if bitwise_excludes(format, right, true, assumptions, facts) {
            Some(false)
        } else {
            match (
                decide_stored_with_facts(assumptions, &facts, &minimum),
                decide_stored_with_facts(assumptions, &facts, &minus_one),
            ) {
                (Some(false), _) | (_, Some(false)) => Some(false),
                (Some(true), Some(true)) => Some(true),
                _ => None,
            }
        };
        Self {
            format,
            known,
            safe,
            exceptional,
        }
    }

    fn paths<V>(
        self,
        facts: ExecutionFacts,
        obligations: Vec<ProofObligation>,
        assumptions: &PureFactContext,
        result: impl FnOnce() -> V,
    ) -> Vec<ExpressionPath<V>> {
        let Self {
            format,
            known,
            safe,
            exceptional,
        } = self;
        let behavior = UndefinedBehavior::SignedDivisionOverflow(format);
        if known == Some(true) {
            return vec![ExpressionPath {
                outcome: ExpressionOutcome::UndefinedBehavior(behavior),
                facts,
                obligations,
            }];
        }
        let mut normal_facts = facts.clone();
        if known.is_none() {
            add_path_fact(&mut normal_facts, assumptions, safe)
                .expect("unknown signed division has a normal path");
        }
        let mut paths = vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(result()),
            facts: normal_facts,
            obligations: obligations.clone(),
        }];
        if known.is_none() {
            let mut bad = facts;
            add_path_fact(&mut bad, assumptions, exceptional)
                .expect("unknown signed division has an exceptional path");
            paths.push(ExpressionPath {
                outcome: ExpressionOutcome::UndefinedBehavior(behavior),
                facts: bad,
                obligations,
            });
        }
        paths
    }
}

pub(super) fn retained_signed_requirement(
    format: MachineIntegerType,
    [left, right]: [MachineOperandView<'_>; 2],
    zero_divisor: &StoredConditionTerm,
    assumptions: &PureFactContext,
) -> Option<ProofObligation> {
    if !retains_written_statement_domains(assumptions) {
        return None;
    }
    let nonzero = Proposition::condition_is(zero_divisor.clone(), false);
    let representable = Proposition::signed_division_exclusion_views(format, left, right);
    let domain = Proposition::And(Box::new(nonzero), Box::new(representable));
    let mut obligation = ProofObligation::verification_condition(domain)
        .with_context("signed division requires a nonzero divisor and a representable quotient")
        .with_statement_entry_required(true);
    obligation.signed_arithmetic_bound = true;
    Some(obligation)
}

pub(in crate::kernel::eval) fn retained_paths(
    format: MachineIntegerType,
    [left, right]: [MachineOperandView<'_>; 2],
    value: ExecutionValue,
    facts: ExecutionFacts,
    mut obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath<ExecutionValue>> {
    let zero = KernelTerm::machine_word(format, 0);
    let zero_view = MachineOperandView::Shared(&zero);
    let equal =
        |a, b| StoredConditionTerm::machine_compare_views(format, CompareRelation::Equal, [a, b]);
    let zero_divisor = equal(right, zero_view);
    if !format.format().is_signed() {
        unsigned_requirement(
            &facts,
            zero_divisor,
            || equal(zero_view, right),
            &mut obligations,
            assumptions,
        );
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(value),
            facts,
            obligations,
        }];
    }
    if let Some(requirement) =
        retained_signed_requirement(format, [left, right], &zero_divisor, assumptions)
    {
        obligations.push(requirement);
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(value),
            facts,
            obligations,
        }];
    }
    let nonzero = |facts, obligations| {
        SignedDivision::check(format, left, right, assumptions, &facts).paths(
            facts,
            obligations,
            assumptions,
            || value,
        )
    };
    let decision = decide_zero(right, &zero_divisor, assumptions, &facts);
    split_zero(
        decision,
        zero_divisor,
        facts,
        obligations,
        assumptions,
        nonzero,
    )
}

pub(super) fn unsigned_requirement(
    facts: &ExecutionFacts,
    zero: StoredConditionTerm,
    reverse: impl FnOnce() -> StoredConditionTerm,
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
) {
    if zero.producer_view().constant() == Some(false) {
        return;
    }
    if let Some((format, CompareRelation::Equal, [left, right])) = zero.producer_view().comparison()
        && let (Some(left), Some(right)) = (
            left.written_literal()
                .and_then(|literal| literal.constant_at(format)),
            right
                .written_literal()
                .and_then(|literal| literal.constant_at(format)),
        )
        && left.bits() != right.bits()
    {
        return;
    }
    let present = |condition| {
        facts.contains_indexed_proposition(&Proposition::condition_is(condition, false))
    };
    let retain = retains_written_statement_domains(assumptions);
    if retain || facts.is_empty() || !(present(zero.clone()) || present(reverse())) {
        obligations.push(
            ProofObligation::nonzero_unsigned_divisor(zero).with_statement_entry_required(retain),
        );
    }
}

pub(super) fn split_zero<V>(
    decision: Option<bool>,
    zero_divisor: StoredConditionTerm,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    nonzero: impl FnOnce(ExecutionFacts, Vec<ProofObligation>) -> Vec<ExpressionPath<V>>,
) -> Vec<ExpressionPath<V>> {
    match decision {
        Some(false) => nonzero(facts, obligations),
        Some(true) => vec![ExpressionPath {
            outcome: ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::DivisionByZero),
            facts,
            obligations,
        }],
        None => {
            let mut normal = facts.clone();
            let mut invalid = facts;
            add_condition_path_fact(&mut normal, assumptions, zero_divisor.clone(), false)
                .expect("undecided divisor has a nonzero path");
            add_condition_path_fact(&mut invalid, assumptions, zero_divisor, true)
                .expect("undecided divisor has a zero path");
            let mut paths = nonzero(normal, obligations.clone());
            paths.push(ExpressionPath {
                outcome: ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::DivisionByZero),
                facts: invalid,
                obligations,
            });
            paths
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::kernel::test_terms::{int32_literal, int32_variable};

    fn terms() -> (KernelTerm, KernelTerm) {
        (int32_variable(970_001), int32_variable(970_002))
    }
    fn result(left: KernelTerm, right: KernelTerm) -> KernelTerm {
        KernelTerm::machine_binary_shared(
            MachineIntegerType::Int32,
            MachineBinaryOp::Divide,
            [left, right],
        )
    }
    fn views<'a>(left: &'a KernelTerm, right: &'a KernelTerm) -> [MachineOperandView<'a>; 2] {
        [left, right].map(MachineOperandView::Shared)
    }

    /// The paths of `left / right` at `int32` once its divisor is nonzero.
    fn apply_nonzero(
        left: KernelTerm,
        right: KernelTerm,
        facts: ExecutionFacts,
        obligations: Vec<ProofObligation>,
        assumptions: &PureFactContext,
        result: fn(KernelTerm, KernelTerm) -> KernelTerm,
    ) -> Vec<ExpressionPath> {
        let [l, r] = views(&left, &right);
        SignedDivision::check(MachineIntegerType::Int32, l, r, assumptions, &facts).paths(
            facts,
            obligations,
            assumptions,
            || word32_value(result(left.clone(), right.clone())),
        )
    }

    #[test]
    fn execution_records_an_ordinary_exclusion_and_exception_pair() {
        let (left, right) = terms();
        let [l, r] = views(&left, &right);
        let domain = Proposition::signed_division_exclusion_views(MachineIntegerType::Int32, l, r);
        let [minimum, minus_one] =
            StoredConditionTerm::signed_division_exception_views(MachineIntegerType::Int32, l, r);
        let exceptional = Proposition::And(
            Box::new(Proposition::condition_is(minimum, true)),
            Box::new(Proposition::condition_is(minus_one, true)),
        );
        let paths = apply_nonzero(
            left.clone(),
            right.clone(),
            ExecutionFacts::new(),
            vec![],
            &PureFactContext::new(),
            result,
        );
        assert_eq!(paths.len(), 2);
        assert!(matches!(paths[0].outcome, ExpressionOutcome::Value(_)));
        assert!(paths[0].facts.contains_proposition(&domain));
        assert!(matches!(
            paths[1].outcome,
            ExpressionOutcome::UndefinedBehavior(_)
        ));
        assert!(paths[1].facts.contains_proposition(&exceptional));
        let facts = PureFactContext::new().assume_proposition(domain);
        let paths = apply_nonzero(left, right, ExecutionFacts::new(), vec![], &facts, result);
        assert_eq!(paths.len(), 1);
        assert!(matches!(paths[0].outcome, ExpressionOutcome::Value(_)));
    }

    #[test]
    fn unsigned_divisor_checks_only_the_two_zero_bounds_without_exporting_the_guard() {
        use crate::kernel::{KernelTermExport, MachineIntegerType as T, test_terms as t};
        let _session = crate::kernel::VerificationSession::enter();
        for (format, spelling) in [(T::UInt32, T::Int32), (T::UInt64, T::UInt64)] {
            let divisor = t::machine_variable(format, crate::kernel::Variable(970_012));
            let zero = KernelTerm::machine_word(spelling, 0);
            for operands in [views(&divisor, &zero), views(&zero, &divisor)] {
                let field = StoredConditionTerm::written_machine_comparison(
                    format,
                    CompareRelation::Equal,
                    operands,
                );
                let obligation = ProofObligation::nonzero_unsigned_divisor(field.clone());
                let exports = KernelTermExport::machine_export_count();
                assert!(!obligation.has_known_zero_divisor(&PureFactContext::new()));
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                for (relation, bits, expected) in [
                    (CompareRelation::LessEqual, 0, true),
                    (CompareRelation::LessThan, 1, true),
                    (CompareRelation::LessEqual, 1, false),
                    (CompareRelation::LessThan, 2, false),
                ] {
                    let endpoint = KernelTerm::machine_word(spelling, bits);
                    let bound = StoredConditionTerm::machine_compare(
                        format,
                        relation,
                        views(&divisor, &endpoint),
                    );
                    let facts = PureFactContext::new().assume_condition(bound, true);
                    let exports = KernelTermExport::machine_export_count();
                    assert_eq!(
                        obligation.has_known_zero_divisor(&facts),
                        expected,
                        "{format:?} {relation:?} {bits}"
                    );
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                }
                assert!(field.root().unwrap().cached_predicate_operands().is_none());
            }
        }
    }

    #[test]
    fn written_division_domain_keeps_the_original_divisor_when_it_is_known() {
        let _session = crate::kernel::VerificationSession::enter();
        let (left, right) = terms();
        let entry = PureFactContext::new().retaining_written_statement_domains();
        let known = entry.clone().assume_condition(
            StoredConditionTerm::machine_compare(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                views(&right, &int32_literal(2)),
            ),
            true,
        );
        let prepare = |context| {
            let [path]: [ExpressionPath; 1] = apply_program_int32_divide(
                left.clone(),
                right.clone(),
                ExecutionFacts::new(),
                Vec::new(),
                context,
            )
            .try_into()
            .expect("written division has one prepared value");
            assert_eq!(path.obligations.len(), 1);
            path
        };
        let before = prepare(&entry);
        let after = prepare(&known);
        assert_eq!(before.outcome, after.outcome);
        assert_eq!(before.obligations, after.obligations);
        assert_eq!(
            before.obligations[0].proposition(),
            &written_division_domain(MachineIntegerType::Int32, &left, &right),
        );
    }

    /// The written domain of `left / right`: a nonzero divisor and a
    /// representable quotient.
    fn written_division_domain(
        format: MachineIntegerType,
        left: &KernelTerm,
        right: &KernelTerm,
    ) -> Proposition {
        let zero = KernelTerm::machine_word(format, 0);
        let zero_divisor = StoredConditionTerm::machine_compare_views(
            format,
            CompareRelation::Equal,
            views(right, &zero),
        );
        let [l, r] = views(left, right);
        Proposition::And(
            Box::new(Proposition::condition_is(zero_divisor, false)),
            Box::new(Proposition::signed_division_exclusion_views(format, l, r)),
        )
    }

    #[test]
    fn division_and_remainder_domains_are_ordinary_fact_stable_propositions() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [MachineIntegerType::Int32, MachineIntegerType::Int64] {
            let [left, right] = [970_001, 970_002]
                .map(|id| crate::kernel::test_terms::machine_variable(format, Variable(id)));
            let wrap = |word: &KernelTerm| match format {
                MachineIntegerType::Int32 => word32_value(word.clone()),
                _ => ProgramValue::Int64(
                    crate::kernel::RetainedInt64::from_operator_result(word.clone()).unwrap(),
                ),
            };
            let [l, r] = views(&left, &right);
            let exclusion = Proposition::signed_division_exclusion_views(format, l, r);
            let zero = KernelTerm::machine_word(format, 0);
            let defined = Proposition::And(
                Box::new(Proposition::condition_is(
                    StoredConditionTerm::machine_compare(
                        format,
                        CompareRelation::Equal,
                        views(&right, &zero),
                    ),
                    false,
                )),
                Box::new(exclusion.clone()),
            );
            for op in [MachineBinaryOp::Divide, MachineBinaryOp::Remainder] {
                for (mode, expected) in [
                    (SpecDivision::CDefined, defined.clone()),
                    // Specification division is total at zero; `MIN / -1`
                    // still overflows the format.
                    (SpecDivision::Total, exclusion.clone()),
                ] {
                    let path = apply_spec_machine_arithmetic(
                        op,
                        mode,
                        &wrap(&left),
                        &wrap(&right),
                        &ExecutionFacts::new(),
                        &[],
                    )
                    .unwrap();
                    assert_eq!(path.obligations.len(), 1);
                    assert_eq!(path.obligations[0].proposition(), &expected);
                    assert!(path.obligations.iter().all(|debt| !debt.is_assumable()));
                }
            }
        }
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../../scaling_tests/kernel/eval/operators/division_domains.rs");
    }
}
