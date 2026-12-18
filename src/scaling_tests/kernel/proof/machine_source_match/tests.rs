use super::*;

#[test]
fn a_typed_call_and_an_arithmetic_source_differ_at_the_root() {
    use crate::instrumentation::measure_deterministic_work as measure;
    let _session = VerificationSession::enter();
    let call = KernelTerm::fixture_call(
        KernelType::machine_integer(MachineIntegerType::Int32),
        "projection".into(),
        vec![],
    );
    for depth in [16, 64, 256] {
        let mut sum = roots::int32_variable(1_006_909);
        for _ in 0..depth {
            sum = roots::int32_add(sum.clone(), sum);
        }
        for (a, b) in [(&call, &sum), (&sum, &call)] {
            let (matched, work) = measure(|| MachineSourceMatcher::same_roots(a, b));
            assert_eq!(matched, Some(false));
            assert!(work < 16, "depth {depth} cost {work}");
        }
    }
}
