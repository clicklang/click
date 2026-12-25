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

/// Supplying a range from a chain of pieces, where only the whole range has a
/// known bound, visits each piece once and no unrelated fact or owner.
#[test]
fn supplying_a_bounded_range_from_a_chain_follows_its_pieces() {
    use crate::kernel::test_terms::{int32_range, int32_var, root_condition::signed_less_equal};
    let supply = |pieces: u64, unrelated: u64| {
        let _session = VerificationSession::enter();
        let base = Address::symbolic(Variable(963_001));
        let cut = |index| int32_var(Variable(964_000 + index));
        let whole = int32_range(base.clone(), cut(0), cut(pieces));
        let mut facts = PureFactContext::new();
        for index in 0..unrelated {
            let other = |side| int32_var(Variable(970_000 + 2 * index + side));
            facts = facts.assume_condition_field(signed_less_equal(other(0), other(1)), true);
        }
        for index in 0..pieces {
            for (left, right) in [(index, index + 1), (0, index + 1), (index + 1, pieces)] {
                facts =
                    facts.assume_condition_field(signed_less_equal(cut(left), cut(right)), true);
            }
        }
        let bounded = crate::kernel::memory_range_span_guard_spellings(&whole)
            .into_iter()
            .fold(facts.clone(), PureFactContext::assume_proposition);
        let mut owned = ResourceContext::new_with_equalities(&bounded);
        for index in 0..unrelated {
            let other = Address::symbolic(Variable(980_000 + index));
            owned.insert_fact(ResourceFact::own_memory(int32_range(other, cut(0), cut(1))));
        }
        for index in 0..pieces {
            owned.insert_fact(ResourceFact::own_memory(int32_range(
                base.clone(),
                cut(index),
                cut(index + 1),
            )));
        }
        let required = ResourceFact::own_memory(whole);
        let refused = owned.clone().without_fact_incrementally(&required, &facts);
        assert!(refused.is_none(), "{pieces} pieces have no known total");
        let (remaining, work) = crate::instrumentation::measure_deterministic_work(|| {
            owned.without_fact_incrementally(&required, &bounded)
        });
        let remaining = remaining.expect("the whole range has a known bound");
        assert_eq!(remaining.facts().len() as u64, unrelated);
        work
    };
    // Unrelated input deepens the ordered indexes by a level or so per step.
    let work = [16, 64, 256].map(|size| supply(3, size));
    assert!(work[2] - work[0] <= 16, "{work:?}");
    let work = [4, 8, 16, 32].map(|pieces| supply(pieces, 0));
    let steps = [work[1] - work[0], work[2] - work[1], work[3] - work[2]];
    assert!(
        steps[1] <= 3 * steps[0] && steps[2] <= 3 * steps[1],
        "{work:?}"
    );
}
