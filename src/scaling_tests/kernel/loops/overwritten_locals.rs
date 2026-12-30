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
        let left = state.values_joined_in(&joined.base, &|_, had| had);
        assert_eq!(left, Some(vec![pointer(2)]));
        work
    };
    let costs = [16, 256, 4_096].map(measure);
    assert!(
        costs.windows(2).all(|pair| pair[1] <= pair[0] + 32),
        "noting an arm visits the pointers joined before it: {costs:?}"
    );
}

/// Asking which locals a pass may find as an earlier one left them reads each
/// statement and each name once, however deep the loops of the body are nested.
#[test]
fn finding_unfollowed_locals_is_linear_in_the_body_and_its_depth() {
    let work = |size: u64, nested: bool| {
        let _session = crate::kernel::VerificationSession::enter();
        let mut head = ExecutionState::new();
        let mut body = ProgramStatement::Skip;
        for index in 0..size {
            let name = format!("z{index}");
            let block = Address::symbolic(Variable(1_000 + index));
            head = head.with_local(name.as_str(), ProgramValue::pointer(block));
            body = ProgramStatement::seq(
                std::sync::Arc::new(crate::kernel::program_assign(&name, variable("q"))),
                std::sync::Arc::new(body),
            );
            if nested {
                body = crate::kernel::program_while(variable("c"), Vec::new(), body);
            }
        }
        // The only free is the last statement found.
        body = ProgramStatement::seq(
            std::sync::Arc::new(body),
            std::sync::Arc::new(ProgramStatement::HeapFree {
                pointer: variable("q"),
            }),
        );
        let environment = ExecutionEnvironment::new();
        let calls = CallsThatFree::new(Some(&environment), &[]);
        let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(may_free_a_block(&body, &calls));
            let known = PureFactContext::new();
            unfollowed_locals(
                &head,
                &body,
                &BTreeSet::new(),
                &BTreeMap::new(),
                &[],
                &known,
            )
        });
        assert_eq!(found.unknown.len() as u64, size);
        work
    };
    for nested in [false, true] {
        let costs = [16, 64, 256].map(|size| work(size, nested));
        assert!(
            costs.windows(2).all(|pair| pair[1] <= 5 * pair[0]),
            "the walk grows faster than the body: {costs:?}"
        );
    }
}

/// Beside `blocks` blocks held before each of `loops` nested loops, a pass makes
/// and frees `own` blocks, then frees one it did not make. The frees of its own
/// visit none of the others, and each of those is marked once.
#[test]
fn blocks_held_before_a_loop_are_marked_once_in_a_pass() {
    let measure = |blocks: u64, loops: u64, own: u64| {
        let _session = crate::kernel::VerificationSession::enter();
        let none = PureFactContext::new();
        let place = |base| Address::new(base, AddressOffset::constant(0));
        let four = || AllocationSize::int32(4);
        let foreign = place(AddressBase::Heap(1));
        let start = SymbolicMemory::new()
            .with_heap_allocation_claim(foreign.clone(), four())
            .unwrap();
        let held_block = |level: u64, index: u64| {
            AddressBase::Symbolic(Variable(1_000 + level * blocks + index))
        };
        let mut state = ExecutionState::new().with_memory(start.clone());
        for level in 0..loops {
            let held = (0..blocks).map(|index| (place(held_block(level, index)), four()));
            state.held_before_loop = Some(std::sync::Arc::new(HeldBeforeLoop {
                start: start.clone(),
                blocks: held.collect::<Vec<_>>().into(),
                values: Default::default(),
                outer: state.held_before_loop.clone(),
            }));
        }
        let free = |state: &mut ExecutionState, block: &Address| {
            let before = state.clone();
            let memory = state
                .memory()
                .clone()
                .free_heap_block(block, &none)
                .ok()
                .unwrap();
            *state = state.clone().with_memory(memory);
            let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                state.note_blocks_held_before_loop(&before)
            });
            work
        };
        let marked = |state: &ExecutionState, block: AddressBase| {
            let mut freed = state.memory().blocks_freed_since(&start);
            freed.any(|(at, _)| at.base == block)
        };
        let mut of_its_own = 0;
        for index in 0..own {
            let block = place(AddressBase::Heap(10 + index));
            let memory = state
                .memory()
                .clone()
                .with_heap_allocation_claim(block.clone(), four())
                .unwrap();
            state = state.with_memory(memory);
            of_its_own += free(&mut state, &block);
        }
        assert!(!marked(&state, held_block(0, 0)));
        let of_another = free(&mut state, &foreign);
        assert!(marked(&state, held_block(0, 0)));
        assert!(marked(&state, held_block(loops - 1, blocks - 1)));
        assert!(state.held_before_loop.is_none());
        (of_its_own, of_another)
    };
    let few = measure(1, 1, 16).0;
    assert!(
        measure(256, 8, 16).0 <= few + 16,
        "a free of the pass's own block visits those held before the loop"
    );
    assert!(
        measure(1, 1, 64).0 <= 5 * few,
        "a free visits the earlier ones of the pass"
    );
    let marked = [16, 64, 256].map(|blocks| measure(blocks, 2, 1).1);
    assert!(
        marked.windows(2).all(|pair| pair[1] <= 6 * pair[0]),
        "marking grows faster than the blocks: {marked:?}"
    );
}

/// Which pointers a way out shows null costs one question for each, whatever
/// else is known there.
#[test]
fn asking_what_a_way_out_shows_null_is_linear_in_the_pointers() {
    let measure = |asked: u64, unrelated: u64| {
        let _session = crate::kernel::VerificationSession::enter();
        let place = |id| {
            Address::new(
                AddressBase::Symbolic(Variable(id)),
                AddressOffset::constant(0),
            )
        };
        let null = |id| {
            Proposition::condition_is(
                crate::kernel::eval::operators::pointer_is_null_condition(place(id)),
                true,
            )
        };
        let facts = (0..unrelated).fold(PureFactContext::new(), |facts, index| {
            facts.assume_proposition(null(10_000 + index))
        });
        // The first is null.
        let facts = facts.assume_proposition(null(1));
        let pointers = (1..=asked)
            .map(|id| (AddressBase::Symbolic(Variable(id)), place(id)))
            .collect();
        let (left, work) = crate::instrumentation::measure_deterministic_work(|| {
            not_shown_null(&pointers, &facts)
        });
        assert_eq!(left.len() as u64, asked - 1);
        assert!(!left.contains(&AddressBase::Symbolic(Variable(1))));
        work
    };
    let sizes = [2, 4, 8, 16].map(|asked| measure(asked, 4));
    assert!(
        sizes.windows(2).all(|pair| pair[1] <= 3 * pair[0]),
        "asking grows faster than the pointers: {sizes:?}"
    );
    assert!(
        measure(256, 4) <= 2 * sizes[3] + 256,
        "every pointer of a large loop is asked"
    );
    let few = measure(8, 4);
    assert!(
        measure(8, 1024) <= few + 64,
        "asking visits what else is known"
    );
}
