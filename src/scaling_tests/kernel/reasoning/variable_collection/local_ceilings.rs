/// The highest local word can be free while only the address is a binder.
/// Overwriting the word in a fork must also leave the parent unchanged.
#[test]
fn local_ceilings_keep_free_and_bound_variables_distinct_across_forks() {
    use crate::kernel::test_terms::{int32_literal_value, int32_variable_value};

    let mut samples = Vec::new();
    for size in [8u64, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let base = ExecutionBudget::KERNEL_VARIABLE_BASE;
        let parent = (0..size)
            .fold(ExecutionState::new(), |state, i| {
                state.with_local(
                    format!("p{i}"),
                    ProgramValue::typed_pointer(
                        Address::symbolic(Variable(base + i)),
                        ProgramType::Int32.ptr(),
                    ),
                )
            })
            .with_local("word", int32_variable_value(base + size));
        let ceilings = |state: &ExecutionState| {
            (
                execution_variable_ceiling(None, |out| {
                    collect_execution_state_bitvector_variables(state, out)
                })
                .0,
                execution_variable_ceiling(None, |out| collect_local_binders(state, out)).0,
            )
        };
        let pointer = Some(Variable(base + size - 1));
        let word = Some(Variable(base + size));
        assert_eq!(ceilings(&parent), (word, pointer));
        let child = parent.clone().with_local("word", int32_literal_value(0));
        let (changed, work) = crate::instrumentation::measure_deterministic_work(|| {
            (ceilings(&child), ceilings(&parent))
        });
        assert_eq!(changed, ((pointer, pointer), (word, pointer)));
        let mut all = BTreeSet::new();
        collect_local_binders(&parent, &mut all);
        assert_eq!(all, (base..base + size).map(Variable).collect());
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= 2 * pair[0] + 16),
        "changing a single word revisited unrelated locals: {samples:?}"
    );
}
