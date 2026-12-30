use super::*;

#[test]
fn branch_join_compares_equal_writes_beside_untouched_memory() {
    let file = crate::surface::parse("int32 pick(int32 x) { ensures result == 1; }").unwrap();
    let parsed = syntax::parse_function(
        "int32 pick(int32 x) { if (x < 0) { x = 1; } else { x = 1; } return x; }",
    )
    .unwrap();
    let function = parsed.to_kernel_function();
    let arguments = [ProgramExpression::value(
        crate::kernel::test_terms::int32_variable_value(72_000),
    )];
    let functions = ExecutionEnvironment::new();
    let resources = ResourceEnvironment::new(&[]);
    let predicates = PredicateEnvironment::new(&[]);
    let click_functions = ClickFunctionEnvironment::new(&[]);
    let theorems = TheoremEnvironment::new(&[]);

    let costs = [16, 128, 1024].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let base = crate::kernel::AddressBase::from("untouched");
        let memory = (0..size).fold(
            SymbolicMemory::new().with_block(base.clone(), size * 4),
            |memory, index| {
                let pointer = Address::new(
                    base.clone(),
                    crate::kernel::AddressOffset::constant(i64::from(index) * 4),
                );
                memory.store(pointer, int32(index))
            },
        );
        let state = ExecutionState::new().with_memory(memory);
        let frontier = ExecutionFrontier::default();
        let mut recorded_states = RecordedStates::new();
        // Ordinary function proofs index their entry before executing the
        // first tactic. Include that setup when building this proof root.
        record_current_statement_entry(
            &frontier,
            &mut recorded_states,
            &state.clone().into(),
            &file.function_blocks()[0],
            &function,
            &arguments,
            crate::surface::ClaimId::test("same-state branch join"),
            0,
            "proof entry",
        )
        .unwrap();
        let root = Proof::for_execution_frontier(
            crate::surface::ClaimId::test("same-state branch join"),
            0,
            ExecutionProofState::at_entry(
                state,
                frontier,
                recorded_states,
                SurfacePropositionMap::default(),
                PersistentSequence::default(),
            ),
            vec![],
            ExecutionProofConstants {
                source_layout: SourceExecutionLayout::new(parsed.body()),
                ..ExecutionProofConstants::default()
            },
            &file.function_blocks()[0],
            &function,
            &parsed,
            &arguments,
            &functions,
            &resources,
            SpecDefinitions::new(&predicates, &click_functions),
            &theorems,
        );
        let (split, record) = root.split_focused_execution_branch().unwrap();
        let arms = split
            .focus_split_arm(&record, true)
            .unwrap()
            .driver()
            .apply_step(ProofStep::Step)
            .unwrap()
            .focus_split_arm(&record, false)
            .unwrap()
            .driver()
            .apply_step(ProofStep::Step)
            .unwrap();
        let (joined, work) = crate::instrumentation::measure_deterministic_work(|| {
            arms.join_focused_execution_split(&record, false, None)
                .unwrap()
        });
        assert!(matches!(
            joined.certificate().steps(),
            [ProofStep::Branch { ensuring: None, .. }]
        ));
        work
    });
    assert!(
        costs.iter().all(|work| *work <= costs[0] + 128),
        "joining fixed arms scaled with untouched memory: {costs:?}"
    );
}
