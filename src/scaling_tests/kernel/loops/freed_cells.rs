use super::*;
use crate::kernel::program_expression::variable;

fn cell(at: u32) -> Address {
    Address::symbolic(Variable(7_000)).offset_by_bytes(8 * at)
}

fn point(at: u64) -> ProgramPoint {
    let block = Address::new(AddressBase::Heap(at), AddressOffset::constant(0));
    let memory = SymbolicMemory::new().with_heap_allocation_claim(block, AllocationSize::int32(4));
    ProgramPoint::at(&crate::kernel::intern_memory(memory.unwrap()))
}

/// One store of a pointer and one free per unit: reading the body costs what
/// the body holds, also when each unit is under its own `if`, which joins what
/// the units before it left.
#[test]
fn finding_the_cells_a_pass_may_leave_freed_is_linear_in_the_body() {
    for under_if in [false, true] {
        finding_the_cells_is_linear(under_if);
    }
}

fn finding_the_cells_is_linear(under_if: bool) {
    let mut costs = Vec::new();
    for size in [16u32, 64, 256] {
        let body = (0..size)
            .map(|index| {
                let pointer = ProgramExpression::PointerOffsetBytes {
                    pointer: Box::new(variable("b")),
                    bytes: (8 * index).into(),
                };
                let unit = ProgramStatement::seq(
                    std::sync::Arc::new(ProgramStatement::TypedStore {
                        pointer,
                        value: variable("m"),
                        value_type: ProgramType::Void.ptr(),
                        access_class: None,
                        volatile: false,
                        pointee_constant: false,
                        source: Default::default(),
                    }),
                    std::sync::Arc::new(ProgramStatement::HeapFree {
                        pointer: variable("m"),
                    }),
                );
                match under_if {
                    true => crate::kernel::program_if(variable("c"), unit, ProgramStatement::Skip),
                    false => unit,
                }
            })
            .reduce(|left, right| {
                ProgramStatement::seq(std::sync::Arc::new(left), std::sync::Arc::new(right))
            })
            .unwrap();
        let state = ExecutionState::new().with_local("b", ProgramValue::pointer(cell(0)));
        let budget = ExecutionBudget::for_new_execution();
        let entry = EnteredAt::new(&state, &budget);
        let environment = ExecutionEnvironment::new();
        let calls = CallsThatFree::new(Some(&environment));
        let (expected, work) = crate::instrumentation::measure_deterministic_work(|| {
            ExpectedCells::of(
                &body,
                &calls,
                &state,
                &entry,
                &PureFactContext::new(),
                &budget,
            )
        });
        assert_eq!(
            expected.left.len(),
            if size > 64 { 1 } else { size as usize }
        );
        costs.push((size, work));
    }
    assert!(
        costs.windows(2).all(|pair| pair[1].1 <= 6 * pair[0].1),
        "reading the body grows faster than it: {costs:?}"
    );
}

/// The pointer read after a loop asks that loop's own step, whatever other
/// loops the path has, and a bounded number of the cells it left freed.
#[test]
fn a_read_after_a_loop_ignores_other_loops_and_bounds_the_cells() {
    let use_after = |loops: u64, cells: u32| {
        let step = point(1);
        let mut state = ExecutionState::new();
        for other in 0..loops {
            let step = point(100 + other).id().unwrap();
            state.cells_across_loops.insert(step, Default::default());
        }
        let left = (0..cells)
            .map(|at| LeftCell::At {
                root: cell(0),
                span: Some((8 * i64::from(at), 8 * i64::from(at))),
                within: None,
            })
            .collect();
        let across = CellsAcrossLoop {
            left: bounded(left).into(),
            ..Default::default()
        };
        state
            .cells_across_loops
            .insert(step.id().unwrap(), across.into());
        let read = crate::kernel::Load::at(step, &cell(2 * cells)).address();
        crate::instrumentation::measure_deterministic_work(|| {
            state.read_across_loop(&read, &PureFactContext::new())
        })
    };
    let costs = [1, 16, 256].map(|loops| {
        let (found, work) = use_after(loops, 4);
        assert_eq!(found, Some((false, None)));
        work
    });
    assert!(costs.iter().all(|cost| *cost == costs[0]), "{costs:?}");
    let costs = [16, 64, 256, 1024].map(|cells| {
        let (found, work) = use_after(1, cells);
        // Past the bound, every cell may be the one left freed.
        assert_eq!(found, Some((cells > 64, None)));
        work
    });
    assert!(
        costs[2] <= costs[1] && costs[3] <= costs[1],
        "a use compares its cell with more than the bound: {costs:?}"
    );
}

/// `links` families, each owning the next on the pointer it takes, the last
/// one its block, beside `others` that own nothing.
fn chained_families(links: usize, others: usize) -> PreparedCompositeResourceDefinitions {
    let family = |name: String, contains| {
        let block = ProgramParameter::new("p", ProgramType::Void.ptr());
        CompositeResourceDefinition::new(name, vec![block], None, false, contains, vec![])
    };
    let chain = (0..links).map(|link| {
        let owned = if link + 1 < links {
            owned_family(format!("link{}", link + 1), variable("p"))
        } else {
            ResourceSpec::token(
                ResourceAccessMode::Own,
                ResourceFact::ALLOCATION_RESOURCE_NAME.into(),
                vec![
                    variable("p"),
                    crate::kernel::program_expression::int32_literal(4),
                ],
                vec![ProgramType::Void.ptr(), ProgramType::Int32],
            )
        };
        family(format!("link{link}"), vec![owned])
    });
    let others = (0..others).map(|other| family(format!("other{other}"), vec![]));
    PreparedCompositeResourceDefinitions::new(chain.chain(others).collect())
}

fn owned_family(name: String, pointer: ProgramExpression) -> ResourceSpec {
    ResourceSpec::composite(
        ResourceAccessMode::Own,
        name,
        vec![pointer],
        vec![ProgramType::Void.ptr()],
    )
}

/// What a callee frees is read from its own clauses and the families they
/// reach, once each, whatever else the file declares.
#[test]
fn the_blocks_a_callee_frees_are_found_in_the_families_it_consumes() {
    let work = |links, others| {
        let callee = ProgramFunction::new(
            ProgramType::Void,
            "release",
            vec![ProgramParameter::new("n", ProgramType::Void.ptr())],
            ProgramStatement::Skip,
        )
        .with_resource_summary(vec![owned_family("link0".into(), variable("n"))], vec![])
        .with_prepared_composite_resource_definitions(&chained_families(links, others));
        let (freed, work) = crate::instrumentation::measure_deterministic_work(|| {
            super::super::calls_that_free::blocks_freed_by(callee.contract_interface())
        });
        assert_eq!(freed, vec![GivenBlock::Argument(0)]);
        work
    };
    assert_eq!(work(4, 0), work(4, 1024));
    let costs = [8, 32, 128].map(|links| work(links, 0));
    assert!(
        costs.windows(2).all(|pair| pair[1] <= 5 * pair[0]),
        "finding the blocks grows faster than the families: {costs:?}"
    );
}

/// A folded resource shows its pointer live by the pointer's own index entry,
/// whatever other resources the path holds.
#[test]
fn a_folded_resource_shows_its_pointer_live_by_the_pointer() {
    let work = |held: u32| {
        let families = chained_families(3, 1);
        let definitions =
            ProgramFunction::new(ProgramType::Void, "f", vec![], ProgramStatement::Skip)
                .with_prepared_composite_resource_definitions(&families);
        let owned = |name: &str, at| {
            ResourceFact::own_composite(name.into(), vec![ProgramValue::pointer(cell(at))])
        };
        let held = (0..held)
            .map(|at| owned("link0", at + 2))
            .chain([owned("link0", 0), owned("other0", 1)]);
        let mut resources = ResourceContext::new();
        for fact in held {
            resources = resources.unchecked_with_fact(fact);
        }
        let mut state = ExecutionState::new().with_resource_context(resources);
        state.loop_definitions = Some(definitions.shared_composite_resource_definitions().clone());
        let assumptions = PureFactContext::new();
        let (shown, work) = crate::instrumentation::measure_deterministic_work(|| {
            [0, 1, 5000].map(|at| state.folded_shows_live(&cell(at), &assumptions))
        });
        assert_eq!(shown, [true, false, false]);
        work
    };
    let costs = [4, 64, 1024].map(work);
    assert!(costs.iter().all(|cost| *cost == costs[0]), "{costs:?}");
}

/// The cells the facts say hold a freed pointer are looked through up to a
/// bound, whatever the shape of the equalities, and unrelated ones cost nothing.
#[test]
fn the_cells_equal_to_a_freed_pointer_are_looked_through_to_a_bound() {
    let pointer = |at: u32| Address::symbolic(Variable(8_000 + u64::from(at)));
    let work = |related: u32, star: bool, others: u32| {
        let pairs = (1..=related)
            .map(|at| (if star { 0 } else { at - 1 }, at))
            .chain((0..others).map(|at| (10_000 + 2 * at, 10_001 + 2 * at)));
        let facts = pairs.fold(PureFactContext::new(), |facts, (left, right)| {
            let [left, right] =
                [left, right].map(|at| Pointer::new(pointer(at), ProgramType::Void.ptr()));
            let equal = StoredConditionTerm::written_pointer_equal(&left, &right);
            facts.assume_condition(equal, true)
        });
        let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
            facts.few_pointer_aliases(&pointer(0), 64)
        });
        assert_eq!(
            found.map(|found| found.len()),
            (related <= 32).then_some(related as usize)
        );
        work
    };
    for star in [false, true] {
        assert_eq!(work(4, star, 0), work(4, star, 32));
        let costs = [16, 48, 80].map(|related| work(related, star, 0));
        assert!(costs.iter().all(|cost| *cost <= 70), "{costs:?}");
    }
}
