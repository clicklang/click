/// Joining two abutting ranges asks one indexed question about the joined
/// length, however many unrelated bounds the context holds.
#[test]
fn joining_ranges_ignores_unrelated_bounds() {
    use crate::kernel::test_terms::{
        int32_literal, int32_range, int32_var, root_condition::signed_less_equal,
    };
    let mut samples = Vec::new();
    for size in [16u64, 64, 256] {
        let _session = VerificationSession::enter();
        let (middle, end) = (int32_var(Variable(961_001)), int32_var(Variable(961_002)));
        let base = Address::symbolic(Variable(961_003));
        let left = int32_range(base.clone(), int32_literal(0), middle.clone());
        let right = int32_range(base.clone(), middle, end.clone());
        let joined = int32_range(base, int32_literal(0), end.clone());
        let mut unbounded = PureFactContext::new();
        for index in 0..size {
            unbounded = unbounded.assume_condition_field(
                signed_less_equal(int32_var(Variable(962_000 + index)), int32_literal(1000)),
                true,
            );
        }
        let bounded = unbounded
            .clone()
            .assume_condition_field(signed_less_equal(int32_literal(0), end.clone()), true)
            .assume_condition_field(
                signed_less_equal(end.clone(), int32_literal(1_073_741_823)),
                true,
            );
        let (merged, work) = crate::instrumentation::measure_deterministic_work(|| {
            [&unbounded, &bounded].map(|facts| merge_memory_ranges(&left, &right, facts))
        });
        assert_eq!(merged, [None, Some(joined.clone())], "size {size}");
        samples.push(work);
    }
    crate::instrumentation::assert_constant_work(&samples);
}
