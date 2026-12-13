use super::*;
use crate::kernel::MachineBinaryOp as Op;
use crate::kernel::MachineCastSpelling;

#[test]
fn ordinary_expression_queries_ignore_unrelated_classes() {
    let mut previous = None;
    for size in [16, 64, 256, 1024] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut graph = EqualityGraph::default();
        for i in 0..size {
            graph.add_int32_equality(
                &word(M::Int32, 950_000 + 2 * i),
                &word(M::Int32, 950_001 + 2 * i),
            );
        }
        graph.add_int32_equality(&word(M::Int32, 940_061), &word(M::Int32, 940_062));
        let build = |x| {
            legacy_cast(
                MachineCastSpelling::UInt64From32,
                binary(
                    M::Int32,
                    Op::BitwiseAnd,
                    binary(M::Int32, Op::Multiply, x, word(M::Int32, 940_063)),
                    word(M::Int32, 940_064),
                ),
            )
        };
        let a = build(word(M::Int32, 940_061));
        let b = build(word(M::Int32, 940_062));
        let (known, work) =
            crate::instrumentation::measure_deterministic_work(|| graph.are_uint64_equal(&a, &b));
        assert!(known);
        if let Some(previous) = previous {
            assert_eq!(work, previous, "ambient size {size}");
        }
        previous = Some(work);
    }
}
#[test]
fn nested_ordinary_expression_registration_and_late_merges_scale_linearly() {
    let _session = crate::kernel::VerificationSession::enter();
    let mut samples = Vec::new();
    for size in [16, 64, 256, 1024] {
        let build = |mut x| {
            for _ in 0..size {
                x = binary(M::Int32, Op::BitwiseAnd, x, word(M::Int32, 940_073));
            }
            x
        };
        let a = build(word(M::Int32, 940_071));
        let b = build(word(M::Int32, 940_072));
        let ((before, after), work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut graph = EqualityGraph::default();
            let before = graph.are_int32_equal(&a, &b);
            graph.add_int32_equality(&word(M::Int32, 940_071), &word(M::Int32, 940_072));
            (before, graph.are_int32_equal(&a, &b))
        });
        assert!(!before);
        assert!(after);
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|p| p[1] <= 5 * p[0]),
        "superlinear work: {samples:?}"
    );
}
