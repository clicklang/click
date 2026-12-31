use super::*;

/// The common stream contains checked facts, including a variable private
/// to an exit. Visibility must omit that variable without interpreting a
/// single generated claim, however many other facts the exits share.
#[test]
fn common_loop_facts_keep_their_bindings_without_lowering() {
    use crate::kernel::test_terms as t;
    use crate::kernel::{CompareRelation, MachineIntegerType, Variable};
    use crate::surface::proof::surface_lowering::count_lowerings;
    use crate::surface::tests::raw_root_comparison;

    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let theorems = TheoremEnvironment::new(&[]);
    let live = Variable(917_301);
    let private = Variable(917_302);
    let state = ExecutionState::new().with_local("n", t::int32_value(t::int32_var(live)));
    let records = RecordedStates::default();
    let names = SurfacePropositionMap::default();
    let available = PureFactList::from_source(&[]);
    let proof = Proof::for_fixed_state_frontier(
        crate::surface::ClaimId::test("loop exit"),
        0,
        &available,
        ParameterBinding::new(&[], &[]),
        FixedStateFrame::new(&state, &state, None, &records),
        &names,
        SpecDefinitions::new(&predicates, &functions),
        &theorems,
        &[],
    );
    let bound = |v, i| {
        ExecutionPureFact::new(Proposition::condition_is(
            raw_root_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                &t::int32_var(v),
                &t::int32_literal(i),
            ),
            true,
        ))
    };
    for n in [1, 8, 64] {
        let facts = (0..n)
            .map(|i| bound(live, i))
            .chain([bound(private, n)])
            .collect();
        let ((visible, added), reads) =
            count_lowerings(|| visible_loop_exit_facts(&facts, BTreeSet::new(), &proof, |_| true));
        assert_eq!(reads, 0);
        assert!(added.is_empty());
        assert_eq!(visible, (0..=n).map(|i| i < n).collect::<Vec<_>>());
    }
}
