//! Native signed division records its ordinary domain, not an opaque overflow
//! atom. The zero-divisor split has already happened on entry here.
use super::*;

/// The XOR with a literal is zero exactly when the other operand equals
/// that literal. A nonzero literal in an OR rules out zero directly.
pub(super) fn decide_zero(
    divisor: &OldMachineTerm,
    zero: &StoredConditionTerm,
    assumptions: &PureFactContext,
    facts: &ExecutionFacts,
) -> Option<bool> {
    let view = MachineOperandView::Old(divisor);
    if let Some((format, operator, [left, right])) = view.binary() {
        if bitwise_excludes(format, divisor, false, assumptions, facts) {
            return Some(false);
        }
        if operator == MachineBinaryOp::BitwiseXor {
            crate::instrumentation::record_deterministic_work(1);
            for (operand, literal) in [(left, right), (right, left)] {
                let Some(literal) = literal.literal() else {
                    continue;
                };
                let equal = condition_for_operand_views(
                    format,
                    CompareRelation::Equal,
                    [operand, MachineOperandView::Old(&literal)],
                );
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
    divisor: &OldMachineTerm,
    minus_one: bool,
    assumptions: &PureFactContext,
    facts: &ExecutionFacts,
) -> bool {
    crate::kernel::proof::arithmetic_special::bitwise_divisor_excludes(
        format,
        MachineOperandView::Old(divisor),
        minus_one,
        |condition, truth| indexed_condition_value(assumptions, facts, &condition) == Some(truth),
    )
}

pub(super) fn apply_nonzero(
    format: MachineIntegerType,
    left: OldMachineTerm,
    right: OldMachineTerm,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    result: fn(OldMachineTerm, OldMachineTerm) -> OldMachineTerm,
) -> Vec<ExpressionPath> {
    let [minimum, minus_one] =
        OldConditionTerm::signed_division_exception_tests(format, &left, &right);
    let safe = Proposition::signed_division_exclusion(format, &left, &right);
    let exceptional = Proposition::And(
        Box::new(Proposition::condition_is(minimum.clone(), true)),
        Box::new(Proposition::condition_is(minus_one.clone(), true)),
    );
    let known = if assumptions.proves_exact(&safe) {
        Some(false)
    } else if assumptions.proves_exact(&exceptional) {
        Some(true)
    } else if bitwise_excludes(format, &right, true, assumptions, &facts) {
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
    let value = match format {
        MachineIntegerType::Int32 => int32(result(left, right)),
        MachineIntegerType::Int64 => ProgramValue::Int64(result(left, right)),
        _ => unreachable!("native signed division width"),
    };
    let mut paths = vec![ExpressionPath {
        outcome: ExpressionOutcome::Value(value),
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

#[cfg(test)]
mod tests {
    use super::*;

    fn terms() -> (OldMachineTerm, OldMachineTerm) {
        (
            OldMachineTerm::Variable(Variable(970_001)),
            OldMachineTerm::Variable(Variable(970_002)),
        )
    }
    fn result(left: OldMachineTerm, right: OldMachineTerm) -> OldMachineTerm {
        OldMachineTerm::Binary {
            format: MachineIntegerType::Int32,
            op: MachineBinaryOp::Divide,
            left: Box::new(left),
            right: Box::new(right),
        }
    }

    #[test]
    fn execution_records_an_ordinary_exclusion_and_exception_pair() {
        let (left, right) = terms();
        let domain =
            Proposition::signed_division_exclusion(MachineIntegerType::Int32, &left, &right);
        let [minimum, minus_one] = OldConditionTerm::signed_division_exception_tests(
            MachineIntegerType::Int32,
            &left,
            &right,
        );
        let exceptional = Proposition::And(
            Box::new(Proposition::condition_is(minimum, true)),
            Box::new(Proposition::condition_is(minus_one, true)),
        );
        let paths = apply_nonzero(
            MachineIntegerType::Int32,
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
        let paths = apply_nonzero(
            MachineIntegerType::Int32,
            left,
            right,
            ExecutionFacts::new(),
            vec![],
            &facts,
            result,
        );
        assert_eq!(paths.len(), 1);
        assert!(matches!(paths[0].outcome, ExpressionOutcome::Value(_)));
    }

    #[test]
    fn division_and_remainder_domains_are_ordinary_fact_stable_propositions() {
        for format in [MachineIntegerType::Int32, MachineIntegerType::Int64] {
            let (left, right) = terms();
            let wrap = |word| match format {
                MachineIntegerType::Int32 => ProgramValue::Int32(word),
                _ => ProgramValue::Int64(word),
            };
            for op in [MachineBinaryOp::Divide, MachineBinaryOp::Remainder] {
                for (mode, expected) in [
                    (
                        SpecDivision::CDefined,
                        Proposition::signed_division_defined(format, &left, &right),
                    ),
                    // Specification division is total at zero; `MIN / -1`
                    // still overflows the format.
                    (
                        SpecDivision::Total,
                        Proposition::signed_division_exclusion(format, &left, &right),
                    ),
                ] {
                    let path = apply_spec_machine_arithmetic(
                        op,
                        mode,
                        &wrap(left.clone()),
                        &wrap(right.clone()),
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
