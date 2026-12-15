use super::*;

#[test]
fn stored_fold_predicate_orders_without_exporting_the_fold() {
    use std::hash::{BuildHasher, RandomState};

    let _session = crate::kernel::VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let literal = KernelTerm::int32_literal(7);
    let hashes = RandomState::new();
    for size in [4, 16, 64] {
        let make = |item| {
            let mut body = KernelTerm::variable(KernelFoldIndex::Int32.ty(), Variable(99_181));
            for bit in 0..size {
                body = KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Add,
                    [body, KernelTerm::int32_literal(bit)],
                );
            }
            KernelFold::new(
                KernelFoldIndex::Int32,
                Variable(99_181),
                Variable(item),
                [
                    KernelTerm::int32_literal(0),
                    KernelTerm::int32_literal(2),
                    KernelTerm::int32_literal(1),
                    body,
                ],
            )
            .unwrap()
            .into_term()
        };
        let [first, second] = [make(99_182), make(99_183)];
        for roots in [
            [first.clone(), second.clone()],
            [first.clone(), second.clone()].map(|fold| {
                KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Add,
                    [fold, KernelTerm::int32_literal(5)],
                )
            }),
        ] {
            let conditions = roots.each_ref().map(|root| {
                StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
                    format,
                    CompareRelation::LessThan,
                    [root.clone(), KernelTerm::int32_literal(7)],
                ))
                .unwrap()
            });
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(conditions[0].cmp(&conditions[1]), Ordering::Less);
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                for (root, condition) in roots.iter().zip(&conditions) {
                    let query = StoredConditionTerm::machine_comparison_lookup(
                        format,
                        CompareRelation::LessThan,
                        [root, &literal].map(MachineOperandView::Shared),
                    );
                    assert_eq!(query(condition), Ordering::Equal);
                    let written = ConditionIdentity::machine_predicate(
                        BitvectorComparisonOp::Compare(format, CompareRelation::LessThan),
                        [root, &literal].map(MachineOperandView::Shared),
                    );
                    assert_eq!(hashes.hash_one(condition), hashes.hash_one(written));
                    let retained =
                        PredicateWord::from_predicate_view(MachineOperandView::Shared(root))
                            .expect("retained fold predicate operand");
                    assert_eq!(
                        hashes.hash_one(retained),
                        hashes.hash_one(
                            if matches!(root.node(), crate::kernel::KernelTermNode::Fold(_)) {
                                PredicateWord::Fold(root)
                            } else {
                                PredicateWord::Arithmetic(root)
                            }
                        )
                    );
                    assert!(
                        condition
                            .root()
                            .unwrap()
                            .cached_predicate_operands()
                            .is_none()
                    );
                }
            });
            assert!(work <= 20 * size as usize + 150, "{size}: {work}");
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }
}

#[test]
fn stored_count_predicate_borrows_application_identity() {
    use std::hash::{BuildHasher, RandomState};

    let _session = crate::kernel::VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
    let seven = KernelTerm::written_machine_literal(format, 7);
    let hashes = RandomState::new();
    let mut work_counts = Vec::new();
    for size in [4, 16, 64] {
        let arguments = vec![PureFunctionArgument::Value(ProgramValue::Void); size];
        let [first, second] = ["count-first", "count-second"]
            .map(|name| SharedPureApplication::intern(name.into(), arguments.clone()));
        let roots = [&first, &second].map(|application| {
            [
                KernelTerm::application_count(application),
                KernelTerm::count_for_observation(format, application, false),
            ]
        });
        let conditions = roots.each_ref().map(|roots| {
            roots.each_ref().map(|root| {
                StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
                    format,
                    CompareRelation::Equal,
                    [root.clone(), KernelTerm::written_machine_literal(format, 7)],
                ))
                .unwrap()
            })
        });
        let operands = [&roots[0][0], &seven].map(MachineOperandView::Shared);
        let query = StoredConditionTerm::machine_comparison_lookup(
            format,
            CompareRelation::Equal,
            operands,
        );
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let written = ConditionIdentity::machine_predicate(
                BitvectorComparisonOp::Compare(format, CompareRelation::Equal),
                operands,
            );
            for (a, b) in conditions[0].iter().zip(&conditions[1]) {
                assert_eq!(a.cmp(b), Ordering::Less);
                assert_eq!(query(a), Ordering::Equal);
                assert_ne!(query(b), Ordering::Equal);
                assert_eq!(hashes.hash_one(a), hashes.hash_one(written));
            }
            assert_eq!(
                hashes.hash_one(PredicateWord::Count(&first)),
                hashes.hash_one(PredicateWord::from_predicate_view(operands[0]).unwrap()),
            );
        });
        work_counts.push(work);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(conditions.iter().flatten().all(|condition| {
            condition
                .root()
                .unwrap()
                .cached_predicate_operands()
                .is_none()
        }));
        for roots in &roots {
            assert_eq!(roots[0], roots[1]);
            assert!(!roots[1].has_cached_machine_leaf());
        }
    }
    assert_eq!(work_counts, vec![work_counts[0]; 3]);
}
