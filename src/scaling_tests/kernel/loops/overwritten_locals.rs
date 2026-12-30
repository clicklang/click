use super::*;
use crate::kernel::program_expression::variable;
use crate::kernel::proof::PureFactStore;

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

/// `count` joins in a row each give the local `z` a new unknown value, beside
/// `others` locals with a joined value of their own. A use of `z` after a free
/// follows back the joins of `z`, up to a limit, and none of the others.
#[test]
fn a_joined_pointer_is_followed_back_through_its_own_joins_only() {
    let measure = |count: u64, others: u64| {
        let _session = crate::kernel::VerificationSession::enter();
        let none = PureFactContext::new();
        let place = |base| Address::new(base, AddressOffset::constant(0));
        let pointer = |index| place(AddressBase::Symbolic(Variable(1_000 + index)));
        let (freed, live) = (place(AddressBase::Heap(1)), place(AddressBase::Heap(2)));
        let memory = [&freed, &live]
            .into_iter()
            .fold(SymbolicMemory::new(), |memory, block| {
                memory
                    .with_heap_allocation_claim(block.clone(), AllocationSize::int32(4))
                    .unwrap()
            });
        let memory = memory.free_heap_block(&freed, &none).ok().unwrap();
        let name = BindingName::from("z");
        let arm = |held: &Address| {
            ExecutionState::new().with_local("z", ProgramValue::pointer(held.clone()))
        };
        let mut state = ExecutionState::new().with_memory(memory);
        for index in 0..others {
            state.note_joined_value(&pointer(10_000 + index), &name, &[arm(&live)]);
        }
        let mut joined = freed.clone();
        for index in 0..count {
            let next = pointer(index);
            state.note_joined_value(&next, &name, &[arm(&joined), arm(&live)]);
            joined = next;
        }
        let used = ProgramValue::pointer(joined);
        let beside = ProgramValue::pointer(pointer(10_000));
        let (used, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::eval::freed_pointer_use(&state, &used, &none)
        });
        assert!(used.is_some());
        assert!(crate::kernel::eval::freed_pointer_use(&state, &beside, &none).is_none());
        work
    };
    let by_joins = [8, 16, 32].map(|count| measure(count, 1));
    assert!(
        by_joins.windows(2).all(|pair| pair[1] <= 3 * pair[0]),
        "following joins grows faster than the joins: {by_joins:?}"
    );
    assert!(
        measure(1_024, 1) <= 3 * by_joins[2],
        "following joins has no limit"
    );
    let by_locals = [16, 256, 1_024].map(|others| measure(4, others));
    assert!(
        by_locals.windows(2).all(|pair| pair[1] <= pair[0] + 32),
        "a use visits the other joined locals: {by_locals:?}"
    );
}

/// A joined pointer keeps the condition of the arm that gave it. Noting that, at
/// the join of two arms, visits what the arms do not have, and none of the
/// `others` joined before them.
#[test]
fn noting_the_arm_of_a_joined_pointer_visits_the_new_ones_only() {
    let measure = |others: u64| {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = |index| Address::symbolic(Variable(1_000 + index));
        let name = BindingName::from("z");
        let arm = |held: &Address| {
            ExecutionState::new().with_local("z", ProgramValue::pointer(held.clone()))
        };
        let mut before = ExecutionState::new();
        for index in 0..others {
            before.note_joined_value(&pointer(10_000 + index), &name, &[arm(&pointer(1))]);
        }
        let joined = pointer(0);
        let mut state = before.clone();
        state.note_joined_value(&joined, &name, &[arm(&pointer(1)), arm(&pointer(2))]);
        let null = crate::kernel::eval::operators::pointer_is_null_condition(pointer(3));
        let case = |value| vec![(null.clone(), value)];
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            state.note_joined_when([&before, &before], [case(true), case(false)]);
        });
        let left = state.values_joined_in(&joined.base, &|_, had| had).unwrap();
        let left: Vec<_> = left.into_iter().map(|value| value.pointer).collect();
        assert_eq!(left, vec![pointer(2)]);
        work
    };
    let costs = [16, 256, 4_096].map(measure);
    assert!(
        costs.windows(2).all(|pair| pair[1] <= pair[0] + 32),
        "noting an arm visits the pointers joined before it: {costs:?}"
    );
}

/// Where two arms join, a joined pointer keeps what each arm had freed. Noting that
/// visits none of the `others` joined before, and a use visits none of the blocks
/// freed `before` the arms.
#[test]
fn what_each_arm_freed_is_kept_without_a_visit_to_what_came_before() {
    let measure = |others: u64, before: u64| {
        let _session = crate::kernel::VerificationSession::enter();
        let none = PureFactContext::new();
        let block = |index| Address::new(AddressBase::Heap(index), AddressOffset::constant(0));
        let pointer = |index| Address::symbolic(Variable(1_000 + index));
        let name = BindingName::from("z");
        let mut start = ExecutionState::new();
        for index in 0..others {
            let arm = ExecutionState::new().with_local("z", ProgramValue::pointer(pointer(1)));
            start.note_joined_value(&pointer(10_000 + index), &name, &[arm]);
        }
        let size = || Some(AllocationSize::int32(4));
        start.note_possibly_freed(
            (0..before)
                .map(|index| (block(100_000 + index), size()))
                .collect(),
        );
        // The first use after a free indexes what is freed, for all later ones.
        let other = ProgramValue::pointer(pointer(7));
        assert!(crate::kernel::eval::freed_pointer_use(&start, &other, &none).is_none());
        let kept = start
            .clone()
            .with_local("z", ProgramValue::pointer(block(1)));
        let mut replaced = start
            .clone()
            .with_local("z", ProgramValue::pointer(block(2)));
        replaced.note_possibly_freed(vec![(block(1), size())]);
        let arms = [&kept, &replaced];
        let mut state = replaced.clone();
        state.note_joined_value(&pointer(0), &name, &arms);
        let ((), noted) = crate::instrumentation::measure_deterministic_work(|| {
            state.note_joined_paths(&arms);
        });
        let joined = ProgramValue::pointer(pointer(0));
        let ask = |state: &ExecutionState| {
            crate::kernel::eval::freed_pointer_use(state, &joined, &none).is_some()
        };
        let (freed, used) = crate::instrumentation::measure_deterministic_work(|| ask(&state));
        assert!(!freed, "only the other arm freed the block");
        let mut again = state.clone();
        again.note_possibly_freed(vec![(block(1), size())]);
        assert!(ask(&again), "the block may be freed after the join");
        let mut unknown = state.clone();
        unknown.note_possibly_freed(vec![(pointer(5), size())]);
        assert!(ask(&unknown), "the freed block may be the one an arm had");
        [noted, used]
    };
    for grown in [
        [16, 256, 4_096].map(|others| measure(others, 1)),
        [16, 256, 4_096].map(|before| measure(1, before)),
    ] {
        assert!(
            grown
                .windows(2)
                .all(|pair| (0..2).all(|cost| pair[1][cost] <= pair[0][cost] + 64)),
            "the cost grows with what came before the arms: {grown:?}"
        );
    }
}

/// Where arms join, a pointer that only one arm's facts tie to a freed block counts
/// as freed. Finding it reads what the arm added to the facts, not the ones before.
#[test]
fn pointers_only_an_arm_knows_freed_cost_what_the_arm_added() {
    let measure = |before: u64, added: u64| {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = |index| Address::symbolic(Variable(1_000 + index));
        let equal = |left, right| {
            let condition = crate::kernel::eval::operators::pointer_equality_condition(
                pointer(left),
                pointer(right),
            );
            Proposition::ConditionIs(condition, true)
        };
        let root = (0..before).fold(PureFactStore::default(), |facts, index| {
            facts.with_fact(equal(100_000 + 2 * index, 100_001 + 2 * index))
        });
        let facts = (0..added).fold(root.clone(), |facts, index| {
            facts.with_fact(equal(10_000 + 2 * index, 10_001 + 2 * index))
        });
        let facts = facts.with_fact(equal(1, 2));
        let start = ExecutionState::new();
        let mut arm = start.clone();
        arm.note_possibly_freed(vec![(pointer(2), Some(AllocationSize::int32(4)))]);
        let (known, work) = crate::instrumentation::measure_deterministic_work(|| {
            pointers_only_an_arm_knows_freed(&start, &arm, &facts, &root)
        });
        assert_eq!(known, vec![(pointer(1), Some(AllocationSize::int32(4)))]);
        let kept = pointers_only_an_arm_knows_freed(&start, &start, &facts, &root);
        assert!(kept.is_empty(), "an arm that freed nothing is not read");
        work
    };
    let costs = [16, 128, 1_024].map(|before| measure(before, 1));
    assert!(
        costs.windows(2).all(|pair| pair[1] <= pair[0] + 64),
        "the cost grows with the facts before the arm: {costs:?}"
    );
    let costs = [32, 128, 512].map(|added| measure(1, added));
    assert!(
        costs.windows(2).all(|pair| pair[1] <= 5 * pair[0]),
        "the cost is not linear in what the arm added: {costs:?}"
    );
}
