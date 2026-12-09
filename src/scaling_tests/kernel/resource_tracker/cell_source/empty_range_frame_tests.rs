// Deterministic work for the structurally empty typed frame rule.
use super::*;

#[test]
fn empty_range_frames_ignore_related_and_unrelated_separation_candidates() {
    for related in [false, true] {
        let mut samples = Vec::new();
        for size in [4u64, 16, 64] {
            let _session = crate::kernel::VerificationSession::enter();
            let base = Address::symbolic(Variable(9_952_000));
            let read = Address::symbolic(Variable(9_952_001));
            let bound = crate::kernel::test_terms::int32_variable(9_952_002);
            let range = crate::kernel::test_terms::int32_range(base.clone(), bound.clone(), bound);
            let mut context = PureFactContext::new();
            for index in 0..size {
                let candidate_base = if related {
                    base.clone()
                } else {
                    Address::symbolic(Variable(9_953_000 + index))
                };
                context = context.assume_proposition(Proposition::ResourceSeparate {
                    left: Box::new(Resource::Memory(
                        crate::kernel::test_terms::int32_literal_range(
                            candidate_base,
                            ((index * 2) as u32),
                            ((index * 2 + 1) as u32),
                        ),
                    )),
                    right: Box::new(Resource::Memory(
                        crate::kernel::test_terms::int32_literal_range(read.clone(), 0u32, 1u32),
                    )),
                });
            }
            let (proof, work) = crate::instrumentation::measure_deterministic_work(|| {
                typed_range_disjoint_from_pointer_evidence(&range, &read, 16, &context)
            });
            assert!(matches!(
                proof,
                Some(RangeDisjointFromPointerEvidence::Empty)
            ));
            samples.push(work);
        }
        assert_eq!(samples, vec![1, 1, 1], "related={related}");
    }
}
