use super::*;

/// A tactic whose rule transfers nothing and states nothing: its whole body
/// is `return;`, as a certified tactic's is.
fn noop_tactic_environment() -> ExecutionEnvironment {
    let tactic = crate::kernel::program_function(
        ProgramType::Void,
        "noop",
        Vec::new(),
        crate::kernel::program_return(ProgramExpression::value(ProgramValue::Void)),
    )
    .with_contract(Vec::new(), Vec::new(), Vec::new(), Vec::new(), true);
    ExecutionEnvironment::new()
        .with_function(tactic.clone())
        .with_verified_function_rule(VerifiedFunctionRule {
            pointer_result: None,
            function: tactic,
            descent_completion: None,
            concrete_loop_exits: None,
            loop_semantics: LoopSemantics::Verify,
            checked_callees: None,
            applied_tactics: Default::default(),
        })
}

fn apply_noop(state: &ExecutionState, environment: &ExecutionEnvironment) -> ExecutionState {
    prepare_verified_tactic_rule(state, "noop", &[], &PureFactContext::new(), environment, 0)
        .expect("the tactic applies")
        .state
}

/// A tactic application runs no C statement, so it reaches no call effect or
/// exit point: a rule that writes nothing leaves the state at its point, and
/// the names recorded there still name it
/// (`docs/internals/user-defined-tactics.md`, "Application").
#[test]
fn a_tactic_application_that_writes_nothing_stays_at_its_point() {
    let _session = crate::kernel::VerificationSession::enter();
    let environment = noop_tactic_environment();
    let mut before = ExecutionState::new()
        .with_population_creation_tracking()
        .with_memory(SymbolicMemory::new());
    before.complete_staged_memory_at_new_point();
    assert!(before.program_point_id().is_some());
    let after = apply_noop(&before, &environment);
    assert_eq!(after.program_point_id(), before.program_point_id());
    assert_eq!(after.memory(), before.memory());
    assert_eq!(
        after.population_effects.creation,
        before.population_effects.creation
    );
    assert!(after.restores_outcome_resource_state(&before));
}

/// The same rule called as a C function still reaches the call's own exit
/// point, which `call(f, j).exit` names.
#[test]
fn a_c_call_to_a_rule_that_writes_nothing_reaches_its_exit_point() {
    let _session = crate::kernel::VerificationSession::enter();
    let environment = noop_tactic_environment();
    let mut before = ExecutionState::new()
        .with_population_creation_tracking()
        .with_memory(SymbolicMemory::new());
    before.complete_staged_memory_at_new_point();
    let function = environment.get_function("noop").expect("declared").clone();
    let mut budget = ExecutionBudget::continuing_from(0);
    let paths = execute_program_function_call_paths(
        &before,
        &function,
        &[],
        &PureFactContext::new(),
        ExecutionContext::apply_verified_rules(&environment),
        &mut budget,
    )
    .expect("the call applies");
    let [path] = paths.as_slice() else {
        panic!("one outcome");
    };
    let FunctionOutcome::Return { state, .. } = &path.outcome else {
        panic!("an ordinary return");
    };
    assert_ne!(state.program_point_id(), before.program_point_id());
    assert_ne!(
        state.population_effects.creation,
        before.population_effects.creation
    );
}

/// Applications in a row stay at one point, and each costs the same work
/// however many came before it.
#[test]
fn consecutive_tactic_applications_stay_at_one_point_with_flat_work() {
    let _session = crate::kernel::VerificationSession::enter();
    let environment = noop_tactic_environment();
    let mut start = ExecutionState::new()
        .with_population_creation_tracking()
        .with_memory(SymbolicMemory::new());
    start.complete_staged_memory_at_new_point();
    let point = start.program_point_id();
    let mut per_application = Vec::new();
    for count in [1usize, 4, 16] {
        let mut state = start.clone();
        let mut last = 0;
        for _ in 0..count {
            let (next, work) = crate::instrumentation::measure_deterministic_work(|| {
                apply_noop(&state, &environment)
            });
            state = next;
            last = work;
        }
        assert_eq!(
            state.program_point_id(),
            point,
            "after {count} applications"
        );
        per_application.push(last);
    }
    assert!(
        per_application.windows(2).all(|pair| pair[0] == pair[1]),
        "the last application's work grew with the number before it: {per_application:?}"
    );
}
