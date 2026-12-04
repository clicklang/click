/// A report can cite many recorded states, each holding many locals, but a
/// rendered fact reads only the states it mentions. Naming tables are built
/// for those states alone: as the cited states' locals grow, rendering a
/// fact that reads none of them builds no tables, and rendering a fact that
/// reads one builds the same tables at every size.
#[test]
fn rendering_a_fact_builds_naming_tables_only_for_the_states_it_reads() {
    use crate::kernel::{ExecutionState, ProgramValue};
    let mut samples = Vec::new();
    for locals in [8u32, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut labels = MemoryStateLabels::default();
        let mut memories = Vec::new();
        for index in 0..32 {
            let memory = SymbolicMemory::new().with_block(format!("cited{index}"), 4);
            let mut state = ExecutionState::new().with_memory(memory.clone());
            for local in 0..locals {
                state = state.with_local(
                    format!("local{local}"),
                    ProgramValue::Int32(OldMachineTerm::constant(local)),
                );
            }
            labels.source_state(&state, format!("region({index}).exit"));
            memories.push(memory);
        }
        let unrelated = Proposition::Equal(
            Term::ProgramValue(ProgramValue::bool_constant(true).into()),
            Term::ProgramValue(ProgramValue::bool_constant(true).into()),
        );
        let before = naming_tables_built();
        let text = render_proposition_labeled(&unrelated, &mut labels);
        let unrelated_built = naming_tables_built() - before;
        let before = naming_tables_built();
        let cited = render_proposition_labeled(&loadable_at(memories[7].clone()), &mut labels);
        let cited_built = naming_tables_built() - before;
        assert!(cited.contains("region(7).exit"), "{cited}");
        samples.push((text, unrelated_built, cited_built));
    }
    assert_eq!(samples[0].1, 0, "{samples:?}");
    assert!(samples[0].2 <= 1, "{samples:?}");
    assert_eq!(samples, [samples[0].clone(), samples[0].clone(), samples[0].clone()]);
}
