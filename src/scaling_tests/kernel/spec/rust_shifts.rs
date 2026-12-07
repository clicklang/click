#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn rust_shifts_are_fact_stable_and_do_not_scan_ambient_facts() {
    let mut samples = Vec::new();
    for size in [32u64, 128, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let x = crate::kernel::RetainedInt8::variable(Variable(699_000));
        let n = OldMachineTerm::var(Variable(699_001));
        let mut base = PureFactContext::new();
        for index in 0..size {
            base = base.assume_condition_field(
                StoredConditionTerm::signed_less_than(
                    OldMachineTerm::var(Variable(700_000 + index)),
                    1000u32.into(),
                ),
                true,
            );
        }
        let bound =
            StoredConditionTerm::unsigned_less_than(n.clone(), OldMachineTerm::uint32_constant(8));
        let defined = base.clone().assume_condition_field(bound.clone(), true);
        let undefined = base.clone().assume_condition_field(bound.clone(), false);
        let impossible = defined.clone().assume_condition_field(bound, false);
        let written = SpecProposition::Comparison {
            left: SpecExpression::RustShiftLeft(
                Box::new(SpecExpression::value(ProgramValue::Int8(x))),
                Box::new(SpecExpression::value(crate::kernel::uint32(n))),
            ),
            operator: ComparisonOperator::Equal,
            right: SpecExpression::value(crate::kernel::int8(0u32)),
        };
        let (lowered, work) = crate::instrumentation::measure_deterministic_work(|| {
            [&base, &defined, &undefined, &impossible].map(|context| {
                crate::kernel::program_lower_spec_proposition_with_checked_obligations(
                    &ExecutionState::new(),
                    &written,
                    None,
                    context,
                    context,
                )
                .unwrap()
            })
        });
        for actual in &lowered[1..] {
            assert_eq!(actual, &lowered[0]);
        }
        assert!(!lowered[0].2.is_empty());
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 32),
        "{samples:?}"
    );
}
