use super::*;

#[test]
fn selecting_head_locals_does_not_scan_the_entry_environment() {
    let _session = crate::kernel::VerificationSession::enter();
    let mut costs = Vec::new();
    for count in [16, 64, 256, 1024] {
        let mut entry = ExecutionState::new().with_local("selected", int32(0));
        for index in 0..count {
            entry = entry.with_local(format!("other{index}"), int32(index));
        }
        let mut variables = KernelVariableGenerator::fresh_for_execution(BTreeSet::new());
        let mut budget = ExecutionBudget::default();
        let (description, work) = crate::persistent::measure_persistent_work(|| {
            LoopHeadLocals::new(
                &entry,
                BTreeSet::from(["selected".into()]),
                &mut variables,
                &mut budget,
            )
            .unwrap()
        });
        assert_eq!(description.values.len(), 1);
        costs.push(work);
    }
    assert!(
        costs[0] > 0 && costs.iter().all(|cost| *cost <= 3 * costs[0]),
        "loop-head local selection: {costs:?}"
    );
}

#[test]
fn loop_head_havoc_ignores_private_scalar_slots() {
    use crate::kernel::primitives::{
        capture_block_registries, restore_block_registries, set_never_address_taken_locals,
    };

    let _session = crate::kernel::VerificationSession::enter();
    let registries = capture_block_registries();
    let names = (0..128)
        .map(|index| BindingName::from(format!("spare{index}")))
        .collect::<Vec<_>>();
    set_never_address_taken_locals(names.iter().cloned().collect());
    let written = Address::symbolic(Variable(954_020));
    let body = ProgramStatement::Store {
        pointer: ProgramExpression::Variable("p".into()),
        value: crate::kernel::program_expression::int32_literal(10),
    };
    let costs = [4, 16, 64, 128].map(|count| {
        let mut entry =
            ExecutionState::new().with_local("p", ProgramValue::pointer(written.clone()));
        let mut memory = SymbolicMemory::new().store(written.clone(), int32(9));
        for name in &names[..count] {
            entry = entry.with_local(name.clone(), int32(7));
            let slot = entry.locals.slot(name).unwrap();
            memory = memory.store(slot.clone(), int32(7));
        }
        let private = entry.locals.slot(&names[0]).unwrap().clone();
        let entry = entry.with_memory(memory);
        let mut variables = KernelVariableGenerator::fresh_for_execution(BTreeSet::new());
        let (after, work) = crate::instrumentation::measure_deterministic_work(|| {
            let (escaped, _) = locals_escaped_and_read(&entry, &body, &PureFactContext::new());
            havoc_loop_modified_locals(
                &entry,
                &body,
                &escaped,
                &mut variables,
                &mut ExecutionBudget::default(),
                None,
                None,
                LoopNewBlocks::default(),
                &BTreeSet::new(),
            )
            .unwrap()
        });
        assert_eq!(after.memory().known_value(&private), Some(int32(7)));
        assert_eq!(after.memory().known_value(&written), None);
        assert_eq!(entry.memory().known_value(&written), Some(int32(9)));
        work
    });
    restore_block_registries(&registries);
    let (min, max) = (costs.iter().min().unwrap(), costs.iter().max().unwrap());
    assert!(
        max - min <= 16,
        "loop-head havoc work with 4/16/64/128 private scalars: {costs:?}"
    );
}

#[test]
fn finding_the_locals_a_loop_writes_through_does_not_scan_the_frame() {
    let _session = crate::kernel::VerificationSession::enter();
    let body = ProgramStatement::Store {
        pointer: ProgramExpression::Variable("p".into()),
        value: crate::kernel::program_expression::int32_literal(10),
    };
    let written = Address::symbolic(Variable(954_021));
    let costs = [16, 64, 256, 1024].map(|count| {
        let mut entry =
            ExecutionState::new().with_local("p", ProgramValue::pointer(written.clone()));
        for index in 0..count {
            entry = entry.with_local(format!("other{index}"), int32(index));
        }
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            locals_escaped_and_read(&entry, &body, &PureFactContext::new()).0
        });
        work
    });
    assert!(
        costs[0] > 0 && costs.iter().all(|cost| *cost <= costs[0] + 4),
        "locals a loop writes through: {costs:?}"
    );
}

#[test]
fn finding_the_locals_a_loop_body_addresses_reads_each_expression_once() {
    let _session = crate::kernel::VerificationSession::enter();
    let zero = || Box::new(crate::kernel::program_expression::int32_literal(0));
    let address = |target| ProgramExpression::AddressOf(Box::new(target));
    // `&p[0]...[0]`, `depth` loads deep, exposes no storage of `p`.
    let nested = |depth: usize| {
        let mut target = ProgramExpression::Variable("p".into());
        for _ in 0..depth {
            target = ProgramExpression::Index(Box::new(target), zero());
        }
        address(target)
    };
    let pointer = Address::symbolic(Variable(954_022));
    let entry = ExecutionState::new().with_local("p", ProgramValue::pointer(pointer));
    let work = |body: &ProgramStatement| {
        let (escaped, work) = crate::instrumentation::measure_deterministic_work(|| {
            locals_escaped_and_read(&entry, body, &PureFactContext::new()).0
        });
        assert!(!escaped.contains(&BindingName::from("p")));
        work
    };
    for costs in [
        [16, 32, 64].map(|depth| work(&ProgramStatement::Return(nested(depth)))),
        // The same number of statements that each take an address.
        [16, 32, 64].map(|length| {
            let statements =
                (0..length).map(|_| std::sync::Arc::new(ProgramStatement::Return(nested(1))));
            work(&ProgramStatement::Seq(
                ProgramStatementSequence::from_statements(statements).unwrap(),
            ))
        }),
    ] {
        assert!(
            costs[0] > 0 && costs[2] <= 5 * costs[0],
            "locals a loop body addresses: {costs:?}"
        );
    }
}
