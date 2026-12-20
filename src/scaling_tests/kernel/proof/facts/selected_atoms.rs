use crate::kernel::test_terms::{int32_literal, int32_var, root_condition};

#[test]
fn shared_selected_atoms_reuse_growing_prefixes_and_cold_dags() {
    for prefixes in [false, true] {
        let mut samples = Vec::new();
        for size in [16, 64, 256] {
            let _session = VerificationSession::enter();
            let format = MachineIntegerType::Int32;
            let mut root =
                KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(1005400));
            let exports = KernelTermExport::machine_export_count();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                for index in 0..size {
                    root = KernelTerm::machine_binary_shared(
                        format,
                        MachineBinaryOp::Add,
                        [root.clone(), root.clone()],
                    );
                    if prefixes || index + 1 == size {
                        let machine =
                            SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap();
                        let mut atoms = BTreeSet::new();
                        collect(&machine, &mut atoms);
                        assert_eq!(
                            atoms,
                            BTreeSet::from([BitvectorEqualityAtomKey::Variable(Variable(1005400))])
                        );
                    }
                }
            });
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            samples.push(work);
        }
        for pair in samples.windows(2) {
            assert!(pair[1] <= pair[0] * 5, "prefixes={prefixes}: {samples:?}");
        }
    }
}

#[test]
fn predicate_atom_selection_visits_shared_conditional_arms_once() {
    let mut samples = Vec::new();
    for depth in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let variable = Variable(1_005_436);
        let guard = KernelTermImport::default().stored_condition(&root_condition::int32_equal(
            int32_var(variable),
            int32_literal(0),
        ));
        let mut choice = KernelTerm::bool_cast(format, guard.clone()).unwrap();
        for _ in 0..depth {
            let cast = KernelTerm::machine_cast_shared(
                crate::kernel::MachineCastSpelling::Generic,
                format,
                format,
                choice.clone(),
            );
            choice = KernelTerm::machine_if_shared(format, [guard.clone(), cast, choice]);
        }
        let zero = int32_literal(0);
        let condition = StoredConditionTerm::written_machine_comparison(
            format,
            CompareRelation::Equal,
            [
                MachineOperandView::Shared(&choice),
                MachineOperandView::Shared(&zero),
            ],
        );
        let exports = KernelTermExport::machine_export_count();
        let (atoms, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut atoms = BTreeSet::new();
            collect_condition_bitvector_atoms(condition.producer_view(), &mut atoms);
            atoms
        });
        assert_eq!(
            atoms,
            BTreeSet::from([
                BitvectorEqualityAtomKey::Variable(variable),
                BitvectorEqualityAtomKey::Constant(0),
            ])
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= pair[0] * 5, "{samples:?}");
    }
}

#[test]
fn predicate_atoms_follow_shared_match_bodies_once() {
    use crate::kernel::{KernelMatch, KernelMatchArm};
    let mut samples = Vec::new();
    for depth in [8, 32, 128] {
        let _session = VerificationSession::enter();
        let mut import = KernelTermImport::default();
        let scrutinee = import.algebraic(&KernelMatch::test_scrutinee(vec![]));
        let variable = Variable(1_005_437);
        let mut root = int32_var(variable);
        for _ in 0..depth {
            let arms = ["Left", "Right"].map(|name| {
                KernelMatchArm::import(&mut import, name, &[], root.clone(), &Default::default())
            });
            root = KernelMatch::fixture(root.ty().clone(), scrutinee.clone(), arms.into())
                .unwrap()
                .into_term();
        }
        let exports = KernelTermExport::machine_export_count();
        let matches = KernelMatch::scalar_output_count();
        let mut atoms = BTreeSet::new();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            collect_predicate_word(&root, &mut atoms, &mut BTreeSet::new());
        });
        assert_eq!(
            atoms,
            BTreeSet::from([BitvectorEqualityAtomKey::Variable(variable)])
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelMatch::scalar_output_count(), matches);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= 5 * pair[0], "{samples:?}");
    }
}
