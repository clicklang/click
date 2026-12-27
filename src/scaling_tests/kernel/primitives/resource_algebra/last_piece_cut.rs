/// A request that ends inside its last piece takes the pieces before it whole
/// and cuts that one. The cut adds nothing for owners, facts or pieces the
/// request does not reach, also when the block has another name there.
#[test]
fn cutting_the_last_piece_of_a_request_follows_only_its_pieces() {
    use crate::kernel::test_terms::{
        int32_range, int32_var, int64_var, root_condition::signed_less_equal, scale_int64_root,
    };
    // `taken` pieces lead up to the one from `cut(taken)` to `cut(taken + 2)`,
    // which the request leaves at `cut(taken + 1)`, and `beyond` pieces follow.
    let supply = |taken: u64, beyond: u64, unrelated: u64, renamed: bool| {
        let _session = VerificationSession::enter();
        let base = Address::symbolic(Variable(991_001));
        // As when a resource says `p->d` of a block whose last piece is held
        // as an argument `a`.
        let held = if renamed {
            let index = int64_var(Variable(991_003));
            Address::symbolic(Variable(991_002)).with_offset(scale_int64_root(index, 4, true))
        } else {
            base.clone()
        };
        let cut = |index| int32_var(Variable(992_000 + index));
        let end = taken + 1;
        let whole = int32_range(base.clone(), cut(0), cut(end));
        let own = |name: &Address, start, end| {
            let range = int32_range(name.clone(), cut(start), cut(end));
            ResourceFact::own_memory(range.with_carrier_of(&whole))
        };
        let mut facts = PureFactContext::new();
        if renamed {
            facts = facts
                .assume_condition_field(StoredConditionTerm::address_equal(&base, &held), true);
        }
        for index in 0..unrelated {
            let other = |side| int32_var(Variable(994_000 + 2 * index + side));
            facts = facts.assume_condition_field(signed_less_equal(other(0), other(1)), true);
        }
        // Pieces past the cut get no order facts: a comparison already pays
        // for each order fact linked to its operands.
        for index in 0..=end {
            facts = facts
                .assume_condition_field(signed_less_equal(cut(index), cut(index + 1)), true)
                .assume_condition_field(signed_less_equal(cut(0), cut(index + 1)), true)
                .assume_condition_field(signed_less_equal(cut(index), cut(end)), true);
        }
        facts = crate::kernel::memory_range_span_guard_spellings(&whole)
            .into_iter()
            .fold(facts, PureFactContext::assume_proposition);
        let mut owned = ResourceContext::new_with_equalities(&facts);
        for index in 0..unrelated {
            let other = Address::symbolic(Variable(996_000 + index));
            owned.insert_fact(ResourceFact::own_memory(int32_range(other, cut(0), cut(1))));
        }
        for index in (0..taken).chain(end + 1..end + 1 + beyond) {
            owned.insert_fact(own(&base, index, index + 1));
        }
        owned.insert_fact(own(&held, taken, taken + 2));
        let required = ResourceFact::own_memory(whole.clone());
        let (remaining, work) = crate::instrumentation::measure_deterministic_work(|| {
            owned.without_fact_incrementally(&required, &facts)
        });
        let remaining = remaining.expect("the last piece holds the end of the request");
        assert_eq!(remaining.facts().len() as u64, unrelated + beyond + 1);
        // What the cut leaves stays with its holder, under the holder's name.
        assert!(remaining.contains_exact_representation(&own(&held, end, end + 1)));
        work
    };
    for renamed in [false, true] {
        // Unrelated input deepens the ordered indexes by a level or so per step.
        let work = [16, 64, 256].map(|size| supply(3, 0, size, renamed));
        assert!(work[2] - work[0] <= 16, "unrelated, {renamed}: {work:?}");
        // The cut is in the second piece, with ever more pieces after it.
        let work = [16, 64, 256].map(|size| supply(1, size, 0, renamed));
        assert!(work[2] - work[0] <= 16, "beyond, {renamed}: {work:?}");
        // The cut is in the last piece of an ever longer chain.
        let work = [4, 8, 16, 32].map(|size| supply(size, 0, 0, renamed));
        let steps = [work[1] - work[0], work[2] - work[1], work[3] - work[2]];
        assert!(
            steps[1] <= 3 * steps[0] && steps[2] <= 3 * steps[1],
            "taken, {renamed}: {work:?}"
        );
    }
}
