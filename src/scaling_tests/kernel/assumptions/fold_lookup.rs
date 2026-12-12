use crate::kernel::{KernelFold, KernelFoldIndex, KernelTermExport, MachineBinaryOp};

#[test]
fn known_fold_comparison_reads_the_graph_without_exporting_operands() {
    let _session = crate::kernel::VerificationSession::enter();
    let context = PureFactContext::new();
    let format = MachineIntegerType::Int32;
    let accumulator = Variable(1_006_685);
    let work = [4, 16, 64].map(|size| {
        let mut body = KernelTerm::variable(KernelFoldIndex::Int32.ty(), accumulator);
        for i in 0..size {
            body = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [body, KernelTerm::int32_literal(i)],
            );
        }
        let fold = KernelFold::new(
            KernelFoldIndex::Int32,
            accumulator,
            Variable(1_006_686),
            [
                KernelTerm::int32_literal(0),
                KernelTerm::int32_literal(2),
                KernelTerm::int32_literal(1),
                body,
            ],
        )
        .unwrap()
        .into_term();
        let condition = StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
            format,
            CompareRelation::Equal,
            [fold.clone(), fold],
        ))
        .unwrap();
        let exports = KernelTermExport::machine_export_count();
        let (known, work) = crate::instrumentation::measure_deterministic_work(|| {
            context.knows_condition_or_stated_separation(&condition, true)
        });
        assert!(known);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(
            condition
                .root()
                .unwrap()
                .cached_predicate_operands()
                .is_none()
        );
        work
    });
    assert!(work.iter().all(|units| *units == work[0]), "{work:?}");
}
