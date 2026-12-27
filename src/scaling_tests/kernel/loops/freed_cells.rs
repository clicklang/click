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
/// the body holds.
#[test]
fn finding_the_cells_a_pass_may_leave_freed_is_linear_in_the_body() {
    let mut costs = Vec::new();
    for size in [16u32, 64, 256] {
        let body = (0..size)
            .map(|index| {
                let pointer = ProgramExpression::PointerOffsetBytes {
                    pointer: Box::new(variable("b")),
                    bytes: (8 * index).into(),
                };
                ProgramStatement::seq(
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
                )
            })
            .reduce(|left, right| {
                ProgramStatement::seq(std::sync::Arc::new(left), std::sync::Arc::new(right))
            })
            .unwrap();
        let state = ExecutionState::new().with_local("b", ProgramValue::pointer(cell(0)));
        let budget = ExecutionBudget::for_new_execution();
        let entry = EnteredAt::new(&state, &budget);
        let (expected, work) = crate::instrumentation::measure_deterministic_work(|| {
            ExpectedCells::of(&body, &state, &entry, &PureFactContext::new(), &budget)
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
