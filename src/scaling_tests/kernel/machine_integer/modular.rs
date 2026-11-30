#[test]
fn residue_projection_reuses_cold_shared_dags_without_export() {
    let mut samples = Vec::new();
    for depth in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let source = shared(MachineIntegerType::Int32, depth);
        let condition = IntegerComparisonOperator::Equal
            .written(source.into(), IntegerTerm::constant_i64(0).into());
        assert!(condition.available_written().is_none());
        let before = KernelTermExport::machine_export_count();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            wrapped_equality_at(MachineIntegerType::UInt32, condition.producer_view(), true)
        });
        assert!(result.is_some());
        assert!(condition.available_written().is_none());
        assert_eq!(KernelTermExport::machine_export_count(), before);
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work == samples[0]),
        "{samples:?}"
    );
}
