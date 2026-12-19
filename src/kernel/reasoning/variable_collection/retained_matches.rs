//! Match readers. Preserve the separate native meanings of free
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
    let mut result = super::term_scope::selected_summary(&matched.arguments[0], summaries);
    for (arm, arm_body) in matched.scoped_arms() {
        for binding in &arm.bindings {
            if checked_collection_checkpoint() {
                return IntegerScopeSummary::default();
            }
            let field = super::term_scope::selected_summary(binding, summaries);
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
    let mut summaries = Default::default();
    let mut result = scrutinee(matched, mode)
        .unwrap_or_else(|| common_variables(&matched.arguments[0], mode, &mut summaries));
    for (arm, body) in matched.scoped_arms() {
        if checked_collection_checkpoint() {
            return;
        }
        let input = common_variables(body, mode, &mut summaries);
        let body = under_arm(arm, &matched.result_type, input, mode, &mut summaries);
        result = union(&result, &body);
    }
    variables.extend(result.iter().copied());
}

/// The selected reading of a scrutinee can differ from the ordinary
/// reading of a value in an argument position.
pub(super) fn scrutinee(matched: &KernelMatch, mode: FoldVariableRead) -> Option<Variables> {
    if mode == FoldVariableRead::ExpressionFree
        && matches!(matched.result_type, KernelType::Program(_))
        && !collecting_connection_variables()
    {
        Some(Variables::default())
    } else if mode == FoldVariableRead::IntegerFree && matched.result_type == KernelType::Integer {
        Some(super::retained_folds::algebraic_integer_variables(
            &matched.arguments[0],
            true,
        ))
    } else {
        None
    }
}

pub(super) fn under_arm(
    arm: &crate::kernel::KernelMatchArm,
    result_type: &KernelType,
    mut body: Variables,
    mode: FoldVariableRead,
    summaries: &mut crate::id_hash::U64Map<Variables>,
) -> Variables {
    // Capture/binder readers visit declarations too. Expression connections
    // include them only for the algebraic result family.
    for binding in &arm.bindings {
        if checked_collection_checkpoint() {
            break;
        }
        if mode == FoldVariableRead::IntegerFree && *result_type == KernelType::Integer {
            if binding.ty() == &KernelType::Integer
                && let KernelTermNode::Variable(variable) = binding.node()
            {
                body = body.without_value(variable);
            }
        } else if mode != FoldVariableRead::ExpressionFree
            || !matches!(result_type, KernelType::Integer | KernelType::Program(_))
        {
            body = union(&body, &common_variables(binding, mode, summaries));
        }
    }
    body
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
                        initial: IntegerTerm::Machine(crate::kernel::test_terms::shared_machine(
                            MachineIntegerType::Int32,
                            crate::kernel::test_terms::int32_var(Variable(2)),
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
        use crate::kernel::KernelMatchArm;
        use crate::kernel::test_terms::{binary_root, int32_literal, int32_var, machine_if};
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut import = KernelTermImport::default();
        let scrutinee = import.algebraic(&KernelMatch::test_scrutinee(vec![
            AlgebraicValueType::Program(ProgramType::Int32),
        ]));
        let arm = KernelMatchArm::import(
            &mut import,
            "Arm",
            &[AlgebraicValue::Program(
                crate::kernel::test_terms::int32_variable_value(2),
            )],
            binary_root!(Int32, Add, int32_var(Variable(2)), int32_var(Variable(3))),
            &Default::default(),
        );
        let common = KernelMatch::fixture(
            KernelType::Program(format.program_type()),
            scrutinee,
            vec![arm],
        )
        .unwrap();
        let conditional = SharedMachineIntegerTerm::from_shared(
            format,
            machine_if(
                &StoredConditionTerm::variable(Variable(1)),
                common.clone().into_term(),
                int32_literal(0),
            ),
        )
        .unwrap();
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            collect_machine_scope_summary(&conditional, &mut HashMap::new()).max,
            3
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        // The binding declares 2 and the body reads 2 and 3: only the body's
        // free variables are collected, and no mode reports a binder.
        for (mode, expected) in [
            (FoldVariableRead::IntegerFree, vec![]),
            (FoldVariableRead::ExpressionFree, vec![2, 3]),
            (FoldVariableRead::MachineCapture, vec![2, 3]),
            (FoldVariableRead::IntegerBinders, vec![]),
            (FoldVariableRead::MachineBinders, vec![]),
        ] {
            let mut actual = BTreeSet::new();
            collect_match_variables(&common, mode, &mut actual);
            assert_eq!(
                actual,
                expected.into_iter().map(Variable).collect(),
                "mode={mode:?}"
            );
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/reasoning/variable_collection/retained_matches.rs");
}
