use super::*;

/// Whether a loop can lose a struct's padding is asked of its body alone, one
/// keyed lookup for each call in it, however many functions the program has.
#[test]
fn asking_whether_a_loop_loses_padding_is_linear_in_its_body() {
    let work = |calls: usize, functions: usize| {
        let mut environment = ExecutionEnvironment::new();
        for index in 0..functions {
            let function = ProgramFunction::new(
                ProgramType::Void,
                format!("f{index}"),
                vec![],
                ProgramStatement::Skip,
            )
            .with_contract(
                vec![],
                vec![],
                vec![],
                vec![crate::kernel::FunctionContractClaim::body_safety()],
                true,
            );
            environment = environment.with_external_function_rule(
                crate::kernel::program_external_function_rule(function).unwrap(),
            );
        }
        let call = |index: usize, name: String| {
            crate::kernel::program_call_value(index as u32, name, vec![]).0
        };
        let body = |last: ProgramStatement| {
            (0..calls).fold(last, |rest, index| {
                let branch = ProgramStatement::If {
                    condition: crate::kernel::program_expression::variable("c"),
                    then_branch: Box::new(call(index, format!("f{}", index % functions))),
                    else_branch: Box::new(ProgramStatement::Skip),
                };
                ProgramStatement::seq(std::sync::Arc::new(branch), std::sync::Arc::new(rest))
            })
        };
        let ask = |body: &ProgramStatement| {
            crate::instrumentation::measure_deterministic_work(|| {
                BodyEffects::of(body, Some(&environment)).loses_padding
            })
        };
        let (known, work) = ask(&body(ProgramStatement::Skip));
        assert!(!known, "no function takes a struct");
        let (unknown, _) = ask(&body(call(calls, "undeclared".into())));
        assert!(unknown, "a function that is not known may take one");
        work
    };
    let by_body = [16, 64, 256].map(|calls| work(calls, 8));
    assert!(
        by_body.windows(2).all(|pair| pair[1] <= 5 * pair[0]),
        "{by_body:?}"
    );
    let by_program = [8, 64, 512].map(|functions| work(16, functions));
    assert!(
        by_program.iter().all(|work| *work <= by_program[0] + 16),
        "{by_program:?}"
    );
}

/// Finding and opening the structs a loop assigns is linear in the
/// assignments, however many other structs the function holds.
#[test]
fn opening_the_padding_a_loop_assigns_is_linear_in_the_assignments() {
    let work = |assigned: u32, others: u32| {
        let _session = crate::kernel::VerificationSession::enter();
        let layout = AggregateLayout::new(
            8,
            4,
            vec![
                AggregateField::new("tag", 0, ProgramType::Int8),
                AggregateField::new("value", 4, ProgramType::Int32),
            ],
        );
        let mut memory = SymbolicMemory::new();
        let mut state = ExecutionState::new();
        let mut body = ProgramStatement::Skip;
        for index in 0..assigned + others {
            let object = SymbolicMemory::local_lifetime_pointer(index.into(), "object");
            memory = memory.with_block(object.base.clone(), 8);
            if index < assigned {
                let name = format!("p{index}");
                state = state.with_local(
                    name.as_str(),
                    ProgramValue::Pointer(Pointer::new(object, ProgramType::Int32.ptr())),
                );
                let copy = ProgramStatement::CopyAggregate {
                    target: crate::kernel::program_expression::variable(name),
                    source: crate::kernel::program_expression::variable("from"),
                    layout: layout.clone(),
                };
                body = ProgramStatement::seq(std::sync::Arc::new(copy), std::sync::Arc::new(body));
            }
        }
        let head = state.with_memory(memory);
        let assumptions = PureFactContext::new();
        let (objects, work) = crate::instrumentation::measure_deterministic_work(|| {
            let pass = PassPadding::of(
                &body,
                head.clone(),
                None,
                &assumptions,
                &mut ExecutionBudget::beside_live_state(),
            )
            .unwrap();
            let count = pass.assigned.len();
            let _ = head.clone().opening_object_padding(pass.assigned);
            count
        });
        assert_eq!(objects, assigned as usize);
        work
    };
    let by_assignments = [8, 32, 128].map(|assigned| work(assigned, 8));
    assert!(
        by_assignments.windows(2).all(|pair| pair[1] <= 5 * pair[0]),
        "{by_assignments:?}"
    );
    let by_others = [8, 64, 512].map(|others| work(8, others));
    assert!(
        by_others.iter().all(|work| *work <= by_others[0] + 16),
        "{by_others:?}"
    );
}

/// The arms of a branch are joined where it ends: finding what a pass leaves
/// written is linear in the branches, one after the other or each in an arm of
/// the last, and never follows their combinations.
#[test]
fn joining_the_arms_of_a_pass_is_linear_in_the_branches() {
    use std::sync::Arc;
    let layout = AggregateLayout::new(
        8,
        4,
        vec![
            AggregateField::new("tag", 0, ProgramType::Int8),
            AggregateField::new("value", 4, ProgramType::Int32),
        ],
    );
    let variable = |name: &str| crate::kernel::program_expression::variable(name);
    let literal = crate::kernel::program_expression::int32_literal;
    let work = |branches: u32, nested: bool, switch: bool| {
        let _session = crate::kernel::VerificationSession::enter();
        let (mut state, mut memory) = (ExecutionState::new(), SymbolicMemory::new());
        let seq = |first, second| ProgramStatement::seq(Arc::new(first), Arc::new(second));
        // Each arm loses the padding of a struct and writes its first word.
        let arm = |name: &str| {
            let copy = ProgramStatement::CopyAggregate {
                target: variable(name),
                source: variable("from"),
                layout: layout.clone(),
            };
            let store = ProgramStatement::TypedStore {
                pointer: variable(name),
                value: literal(1),
                value_type: ProgramType::Int32,
                access_class: None,
                volatile: false,
                pointee_constant: false,
                source: Default::default(),
            };
            seq(copy, store)
        };
        let branch = |first, second| {
            if switch {
                let case = |value, body| SwitchCase {
                    value,
                    body: Box::new(seq(body, ProgramStatement::Break)),
                };
                return ProgramStatement::Switch {
                    expression: literal(1),
                    cases: vec![case(Some(1), first), case(None, second)],
                };
            }
            ProgramStatement::If {
                condition: literal(1),
                then_branch: Box::new(first),
                else_branch: Box::new(second),
            }
        };
        let mut body = ProgramStatement::Skip;
        for index in 0..branches {
            let object = SymbolicMemory::local_lifetime_pointer(index.into(), "object");
            memory = memory.with_block(object.base.clone(), 8);
            let name = format!("p{index}");
            let pointer = Pointer::new(object, ProgramType::Int32.ptr());
            state = state.with_local(name.as_str(), ProgramValue::Pointer(pointer));
            body = if nested {
                branch(seq(body, arm(&name)), arm(&name))
            } else {
                seq(body, branch(arm(&name), arm(&name)))
            };
        }
        let head = state.with_memory(memory);
        let assumptions = PureFactContext::new();
        let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
            let budget = &mut ExecutionBudget::beside_live_state();
            let pass = PassPadding::of(&body, head.clone(), None, &assumptions, budget).unwrap();
            (pass.written_last().len(), pass.assigned.len())
        });
        // Every struct is assigned in both arms; the last branch wrote its own.
        assert_eq!(found, (1, 2 * branches as usize));
        work
    };
    for (nested, switch) in [(false, false), (true, false), (false, true), (true, true)] {
        let samples = [4, 8, 16, 64].map(|branches| work(branches, nested, switch));
        assert!(
            samples[1] <= 2 * samples[0] + 8
                && samples[2] <= 2 * samples[1] + 8
                && samples[3] <= 4 * samples[2] + 8,
            "nested {nested}, switch {switch}: {samples:?}"
        );
    }
}

/// Sharing what the ways out of a loop leave unwritten costs what differs
/// between them, however many other structs the memory names.
#[test]
fn sharing_the_padding_loop_exits_leave_unwritten_is_linear_in_what_differs() {
    let work = |lent: u32, others: u32| {
        let _session = crate::kernel::VerificationSession::enter();
        let padding = ObjectPadding::outside_runs(8, [(0, 4)]).unwrap();
        let at = |index: u32| {
            let object = Address::symbolic(Variable(u64::from(index) + 1));
            (object, Some(1), padding.clone())
        };
        let head = ExecutionState::new().opening_object_padding((0..others).map(at));
        let mut left = head.clone();
        let mut right = head.opening_object_padding((others..others + lent).map(at));
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            ExecutionState::share_padded_objects(vec![&mut left, &mut right]);
        });
        for index in 0..others + lent {
            let (object, _, _) = at(index);
            assert!(left.memory().names_padded_objects(&object));
            assert!(right.memory().names_padded_objects(&object));
        }
        work
    };
    let by_lent = [8, 32, 128].map(|lent| work(lent, 8));
    assert!(
        by_lent.windows(2).all(|pair| pair[1] <= 5 * pair[0]),
        "{by_lent:?}"
    );
    let by_others = [8, 64, 512].map(|others| work(8, others));
    assert!(
        by_others.iter().all(|work| *work <= by_others[0] + 16),
        "{by_others:?}"
    );
}
