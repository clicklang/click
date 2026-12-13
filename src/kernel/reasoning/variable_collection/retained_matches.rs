//! Prepared match readers. Preserve the separate native meanings of free
//! Integer variables, expression connections, capture reservations and binders.
use super::retained_folds::{FoldVariableRead, common_variables, union};
use super::*;
use crate::kernel::{KernelMatch, KernelTermNode, KernelType};

type Variables = crate::persistent::PersistentSet<Variable>;

pub(super) fn machine_scope_summary(
    matched: &KernelMatch,
    summaries: &mut ScopeSummaries,
) -> IntegerScopeSummary {
    scope_summary(matched, summaries, |body, summaries| {
        collect_machine_operand_scope_summary(MachineOperandView::Shared(body), summaries)
    })
}

/// The scope summary of a match whose arm bodies `read_body` reads: the
/// scrutinee, each arm's bindings, and each body.
pub(super) fn scope_summary(
    matched: &KernelMatch,
    summaries: &mut ScopeSummaries,
    read_body: fn(&KernelTerm, &mut ScopeSummaries) -> IntegerScopeSummary,
) -> IntegerScopeSummary {
    let mut export = KernelTermExport::default();
    let scrutinee = export
        .algebraic(&matched.arguments[0])
        .expect("match scrutinee");
    let mut result = collect_algebraic_scope_summary(&scrutinee, summaries);
    for (arm, arm_body) in matched.arms.iter().zip(&matched.arguments[1..]) {
        for binding in &arm.bindings {
            if checked_collection_checkpoint() {
                return IntegerScopeSummary::default();
            }
            let field = if binding.is_shared_machine_operand() {
                collect_machine_operand_scope_summary(
                    MachineOperandView::Shared(binding),
                    summaries,
                )
            } else if binding.ty() == &KernelType::Integer {
                collect_integer_scope_summary_shared(
                    &SharedIntegerTerm::from_root(binding.clone()),
                    summaries,
                )
            } else {
                collect_scope_summary_in_argument(
                    &export.argument(binding).expect("match binding"),
                    summaries,
                )
            };
            result.merge(field);
        }
        if checked_collection_checkpoint() {
            return IntegerScopeSummary::default();
        }
        result.merge(read_body(arm_body, summaries));
    }
    result
}

pub(crate) fn collect_match_variables(
    matched: &KernelMatch,
    mode: FoldVariableRead,
    variables: &mut BTreeSet<Variable>,
) {
    let mut summaries = std::collections::HashMap::new();
    let result = match_variables(matched, mode, &mut summaries);
    variables.extend(result.iter().copied());
}

pub(super) fn match_variables(
    matched: &KernelMatch,
    mode: FoldVariableRead,
    summaries: &mut std::collections::HashMap<u64, Variables>,
) -> Variables {
    let integer_result = matched.result_type == KernelType::Integer;
    let machine_result = matches!(matched.result_type, KernelType::Program(_));
    let scrutinee = &matched.arguments[0];
    let mut result = if mode == FoldVariableRead::ExpressionFree
        && machine_result
        && !collecting_connection_variables()
    {
        Variables::default()
    } else if mode == FoldVariableRead::IntegerFree && integer_result {
        // The native Integer match uses the algebraic *free* Integer reader;
        // ordinary argument collection deliberately has a different meaning.
        super::retained_folds::algebraic_integer_variables(scrutinee, true)
    } else {
        common_variables(scrutinee, mode, summaries)
    };
    for (arm, body) in matched.arms.iter().zip(&matched.arguments[1..]) {
        if checked_collection_checkpoint() {
            break;
        }
        let mut body = common_variables(body, mode, summaries);
        if mode == FoldVariableRead::IntegerFree && integer_result {
            for binding in &arm.bindings {
                if checked_collection_checkpoint() {
                    break;
                }
                if binding.ty() == &KernelType::Integer
                    && let KernelTermNode::Variable(variable) = binding.node()
                {
                    body = body.without_value(variable);
                }
            }
        } else if mode != FoldVariableRead::ExpressionFree || (!integer_result && !machine_result) {
            // Capture/binder readers visit declarations too. Expression
            // connections include them only for the algebraic result family.
            for binding in &arm.bindings {
                if checked_collection_checkpoint() {
                    break;
                }
                let binding = common_variables(binding, mode, summaries);
                body = union(&body, &binding);
            }
        }
        result = union(&result, &body);
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{AlgebraicIntegerMatchArm, KernelMatch, KernelTermImport};

    #[test]
    fn retained_match_readers_preserve_each_native_collection_mode() {
        let _session = crate::kernel::VerificationSession::enter();
        let native = IntegerTerm::AlgebraicMatch {
            scrutinee: Box::new(KernelMatch::test_scrutinee(vec![
                AlgebraicValueType::Integer,
            ])),
            arms: vec![AlgebraicIntegerMatchArm {
                variant: "Arm".into(),
                bindings: vec![AlgebraicValue::Integer(IntegerTerm::Variable(Variable(2)))],
                binding_names: Default::default(),
                body: IntegerTerm::Add(
                    IntegerTerm::Variable(Variable(2)).into(),
                    IntegerTerm::RangeFold {
                        index: IntegerRangeFoldIndex::Integer {
                            start: IntegerTerm::constant_i64(0).into(),
                            end: IntegerTerm::Variable(Variable(3)).into(),
                        },
                        initial: IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
                            MachineIntegerType::Int32,
                            OldMachineTerm::var(Variable(2)),
                        ))
                        .into(),
                        accumulator: Variable(4),
                        item: Variable(5),
                        body: IntegerTerm::Add(
                            IntegerTerm::Variable(Variable(4)).into(),
                            IntegerTerm::Variable(Variable(6)).into(),
                        )
                        .into(),
                    }
                    .into(),
                )
                .into(),
            }],
        };
        let common =
            KernelMatch::import_integer(&mut KernelTermImport::default(), &native).unwrap();
        for mode in [
            FoldVariableRead::IntegerFree,
            FoldVariableRead::ExpressionFree,
            FoldVariableRead::MachineCapture,
            FoldVariableRead::IntegerBinders,
            FoldVariableRead::MachineBinders,
        ] {
            let mut expected = BTreeSet::new();
            match mode {
                FoldVariableRead::IntegerFree => {
                    collect_integer_free_variables(&native, &mut expected)
                }
                FoldVariableRead::ExpressionFree => {
                    collect_integer_variables(&native, &mut expected)
                }
                FoldVariableRead::MachineCapture => {
                    collect_integer_capture_bitvector_variables(&native, &mut expected)
                }
                _ => {
                    let mut integer = BTreeSet::new();
                    let mut machine = BTreeSet::new();
                    collect_integer_binder_variables(&native, &mut integer, &mut machine);
                    expected = if mode == FoldVariableRead::IntegerBinders {
                        integer
                    } else {
                        machine
                    };
                }
            }
            let mut actual = BTreeSet::new();
            collect_match_variables(&common, mode, &mut actual);
            assert_eq!(actual, expected, "mode={mode:?}");
        }
        let root = KernelTermImport::default().integer(&native.clone().into());
        let stored =
            Term::Integer(crate::kernel::StoredIntegerTerm::from_root(root.clone()).unwrap());
        let mut expected = BTreeSet::new();
        collect_integer_variables(&native, &mut expected);
        let mut actual = BTreeSet::new();
        collect_term_bitvector_variables(&stored, &mut actual);
        assert_eq!(actual, expected);
        let mut fresh = BTreeSet::new();
        crate::kernel::reasoning::substitution::collect_proposition_bound_variables(
            &Proposition::Equal(stored, Term::Integer(IntegerTerm::constant_i64(0).into())),
            &mut fresh,
        );
        assert_eq!(fresh, expected);
        assert!(!root.has_cached_native_argument());
    }

    #[test]
    fn retained_machine_match_readers_preserve_declaration_and_connection_rules() {
        let native = OldMachineTerm::AlgebraicMatch {
            scrutinee: Box::new(KernelMatch::test_scrutinee(vec![
                AlgebraicValueType::Program(ProgramType::Int32),
            ])),
            arms: vec![AlgebraicBitvectorMatchArm {
                variant: "Arm".into(),
                bindings: vec![AlgebraicValue::Program(crate::kernel::int32(
                    crate::kernel::StoredMachineTerm::variable(
                        crate::kernel::MachineIntegerType::Int32,
                        Variable(2),
                    ),
                ))],
                binding_names: Default::default(),
                body: OldMachineTerm::written_binary(
                    MachineIntegerType::Int32,
                    MachineBinaryOp::Add,
                    OldMachineTerm::var(Variable(2)),
                    OldMachineTerm::var(Variable(3)),
                ),
            }],
        };
        let format = MachineIntegerType::Int32;
        let conditional = OldMachineTerm::If {
            condition: StoredConditionTerm::variable(Variable(1)),
            then_term: Box::new(native.clone()),
            else_term: Box::new(OldMachineTerm::constant(0)),
        };
        let expected = collect_bitvector_scope_summary(&conditional, &mut HashMap::new()).max;
        assert_eq!(expected, 3);
        let conditional = SharedMachineIntegerTerm::from_shared(
            format,
            KernelTermImport::default()
                .machine_arithmetic(format, &conditional)
                .unwrap(),
        )
        .unwrap();
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            collect_machine_scope_summary(&conditional, &mut HashMap::new()).max,
            expected
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let common = KernelMatch::import_machine(
            &mut KernelTermImport::default(),
            MachineIntegerType::Int32,
            &native,
        )
        .unwrap();
        for mode in [
            FoldVariableRead::IntegerFree,
            FoldVariableRead::ExpressionFree,
            FoldVariableRead::MachineCapture,
            FoldVariableRead::IntegerBinders,
            FoldVariableRead::MachineBinders,
        ] {
            let mut expected = BTreeSet::new();
            super::super::retained_folds::collect_machine_leaf(
                &native,
                mode,
                &mut expected,
                &mut SeenTerms::default(),
            );
            let mut actual = BTreeSet::new();
            collect_match_variables(&common, mode, &mut actual);
            assert_eq!(actual, expected, "mode={mode:?}");
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/reasoning/variable_collection/retained_matches.rs");
}
