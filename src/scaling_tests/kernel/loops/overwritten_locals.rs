use super::*;
use crate::kernel::program_expression::variable;

/// One pointer local per unit, assigned under both arms of its own `if` and
/// freed under one: each walk costs what each `if` changes, not what came
/// before it.
#[test]
fn finding_overwritten_locals_is_linear_in_the_body() {
    let mut costs = Vec::new();
    for size in [16usize, 64, 256] {
        let assign = |name: &str| crate::kernel::program_assign(name, variable("p"));
        let mut names = BTreeSet::new();
        let mut items = Vec::new();
        for index in 0..size {
            let name = format!("z{index}");
            names.insert(BindingName::from(name.as_str()));
            items.push(crate::kernel::program_if(
                variable("c"),
                assign(&name),
                assign(&name),
            ));
            items.push(crate::kernel::program_if(
                variable("c"),
                ProgramStatement::HeapFree {
                    pointer: variable(&name),
                },
                ProgramStatement::Skip,
            ));
        }
        let body = items
            .into_iter()
            .reduce(|left, right| {
                ProgramStatement::seq(std::sync::Arc::new(left), std::sync::Arc::new(right))
            })
            .unwrap();
        let mut read = BTreeSet::new();
        let start = ReadsSoFar {
            assigned: Default::default(),
            reachable: Default::default(),
        };
        let mut reads = Some(start);
        let environment = ExecutionEnvironment::new();
        let calls = CallsThatFree::new(Some(&environment), &[]);
        let mut open = PersistentMap::default();
        for name in &names {
            open.insert(name.clone(), ());
        }
        let mut freed = BTreeSet::new();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            reads_before_assignment(&body, &names, &calls, &mut reads, &mut read);
            frees_last(&body, &calls, &mut Some(open), &mut freed);
        });
        assert!(read.is_empty());
        assert_eq!(freed, names);
        assert_eq!(reads.unwrap().assigned.len(), size);
        costs.push((size, work));
    }
    assert!(
        costs.windows(2).all(|pair| pair[1].1 <= 6 * pair[0].1),
        "the walk grows faster than the body: {costs:?}"
    );
}

/// One pointer load per unit, under an `if` or in an inner loop, among as many locals whose addresses are taken,
/// half of them assigned before the loads: the first load finds the rest, and
/// no later one visits any local again.
#[test]
fn reads_through_pointers_visit_each_local_once() {
    let mut costs = Vec::new();
    for size in [16usize, 64, 256] {
        let mut names = BTreeSet::new();
        let mut reachable = PersistentMap::default();
        let mut items = Vec::new();
        for index in 0..size {
            let name = format!("z{index}");
            names.insert(BindingName::from(name.as_str()));
            reachable.insert(BindingName::from(name.as_str()), ());
            if index % 2 == 0 {
                items.push(crate::kernel::program_assign(&name, variable("p")));
            }
        }
        for index in 0..size {
            let load = ProgramExpression::Load(Box::new(variable("q")));
            let load = crate::kernel::program_assign("u", load);
            items.push(if index % 2 == 0 {
                crate::kernel::program_if(variable("c"), load, ProgramStatement::Skip)
            } else {
                crate::kernel::program_while(variable("c"), Vec::new(), load)
            });
        }
        let body = items
            .into_iter()
            .reduce(|left, right| {
                ProgramStatement::seq(std::sync::Arc::new(left), std::sync::Arc::new(right))
            })
            .unwrap();
        let mut read = BTreeSet::new();
        let mut reads = Some(ReadsSoFar {
            assigned: Default::default(),
            reachable: reachable.clone(),
        });
        let mut freed = BTreeSet::new();
        let environment = ExecutionEnvironment::new();
        let calls = CallsThatFree::new(Some(&environment), &[]);
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            reads_before_assignment(&body, &names, &calls, &mut reads, &mut read);
            frees_last(&body, &calls, &mut Some(reachable), &mut freed);
        });
        assert_eq!(read.len(), size / 2);
        assert!(freed.is_empty());
        costs.push((size, work));
    }
    assert!(
        costs.windows(2).all(|pair| pair[1].1 <= 6 * pair[0].1),
        "the walk grows faster than the body: {costs:?}"
    );
}

/// A loop's exit records the pointers its facts state equal to a freed one,
/// at a fixed cost for each fact.
#[test]
fn recording_equal_freed_pointers_is_linear_in_the_exits_facts() {
    let mut costs = Vec::new();
    for size in [16u64, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let place = |base| Address::new(base, AddressOffset::constant(0));
        let pointer = |index| place(AddressBase::Symbolic(Variable(1_000 + index)));
        let none = PureFactContext::new();
        let freed = place(AddressBase::Heap(1));
        let memory = SymbolicMemory::new()
            .with_heap_allocation_claim(freed.clone(), AllocationSize::int32(4))
            .and_then(|memory| memory.free_heap_block(&freed, &none).ok())
            .unwrap();
        let state = ExecutionState::new().with_memory(memory);
        let equal = |left: &Address, right: &Address| {
            let condition = StoredConditionTerm::address_equal(left, right);
            ExecutionPureFact::new(Proposition::condition_is(condition, true))
        };
        let mut facts = vec![equal(&pointer(0), &freed)];
        facts.extend((1..size).map(|index| equal(&pointer(2 * index), &pointer(2 * index + 1))));
        let facts = ExecutionFacts::from(facts);
        let (state, work) = crate::instrumentation::measure_deterministic_work(|| {
            with_equal_pointers_freed(state, &facts, None, &none)
        });
        assert!(state.maybe_freed.contains_key(&pointer(0).base));
        assert!(!state.maybe_freed.contains_key(&pointer(2).base));
        costs.push((size, work));
    }
    assert!(
        costs.windows(2).all(|pair| pair[1].1 <= 5 * pair[0].1),
        "the walk grows faster than the facts: {costs:?}"
    );
}
