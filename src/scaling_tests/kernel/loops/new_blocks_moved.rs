use super::*;
use crate::kernel::program_expression::variable;

fn moved(body: &ProgramStatement, entry: &ExecutionState) -> NewBlocksMoved {
    let facts = PureFactContext::default();
    let mut budget = ExecutionBudget::default();
    new_blocks_moved(body, entry, &BTreeSet::new(), &facts, &mut budget).expect("a scanned body")
}

/// A chain of locals, each assigned from the next. If one of them may take a new
/// block, all are marked; if none may, none is. Either way the work is linear in
/// the body.
#[test]
fn asking_whether_a_loop_moves_a_new_block_is_linear_in_the_body() {
    let block = Address::new(
        crate::kernel::primitives::AddressBase::Heap(996_300),
        crate::kernel::AddressOffset::constant(0),
    );
    let memory = SymbolicMemory::new()
        .with_heap_allocation_claim(block.clone(), AllocationSize::int32(4))
        .expect("a new allocation");
    let search = |links: usize, source: Address| {
        let pointer = |address| {
            ProgramValue::Pointer(crate::kernel::primitives::Pointer::new(
                address,
                ProgramType::Int32.ptr(),
            ))
        };
        let mut entry = ExecutionState::new().with_memory(memory.clone());
        for index in 0..links {
            entry = entry.with_local(format!("z{index}"), pointer(Address::null()));
        }
        entry = entry.with_local(format!("z{links}"), pointer(source));
        let target = Address::symbolic(Variable(996_301));
        entry = entry.with_local(
            "cell",
            ProgramValue::Pointer(crate::kernel::primitives::Pointer::new(
                target,
                ProgramType::Int32.ptr().ptr(),
            )),
        );
        let mut body = ProgramStatement::Store {
            pointer: variable("cell"),
            value: variable("z0"),
        };
        for index in 0..links {
            let next = variable(format!("z{}", index + 1));
            let assign = crate::kernel::program_assign(format!("z{index}"), next);
            body = ProgramStatement::seq(std::sync::Arc::new(body), std::sync::Arc::new(assign));
        }
        crate::instrumentation::measure_deterministic_work(|| {
            moved(&body, &entry)
        })
    };
    let costs = [16, 64, 256].map(|links| {
        let (found, work) = search(links, block.clone());
        assert!(found.stored, "links={links}");
        assert_eq!(found.assigned.len(), links);
        let (other, unmoved) = search(links, Address::symbolic(Variable(996_302)));
        assert_eq!(other, NewBlocksMoved::default(), "links={links}");
        work.max(unmoved)
    });
    assert!(
        costs.windows(2).all(|pair| pair[1] <= 6 * pair[0]),
        "the search grows faster than the body: {costs:?}"
    );
}

/// The same for the parts of a pointer: integers read from memory that may hold
/// one, passed down a chain of locals and stored.
#[test]
fn asking_whether_a_loop_moves_parts_of_a_new_block_is_linear_in_the_body() {
    let block = Address::new(
        crate::kernel::primitives::AddressBase::Heap(996_310),
        crate::kernel::AddressOffset::constant(0),
    );
    let memory = SymbolicMemory::new()
        .with_heap_allocation_claim(block, AllocationSize::int32(4))
        .expect("a new allocation")
        .with_unnamed_new_block();
    let search = |links: usize, reads_memory: bool| {
        let mut entry = ExecutionState::new().with_memory(memory.clone());
        for index in 0..=links {
            entry = entry.with_local(format!("t{index}"), ProgramValue::int32_literal(0));
        }
        for (name, variable) in [("from", 996_311), ("to", 996_312)] {
            entry = entry.with_local(
                name,
                ProgramValue::Pointer(crate::kernel::primitives::Pointer::new(
                    Address::symbolic(Variable(variable)),
                    ProgramType::Int32.ptr(),
                )),
            );
        }
        let read = ProgramExpression::Load(Box::new(variable("from")));
        let mut body = match reads_memory {
            true => crate::kernel::program_assign(format!("t{links}"), read),
            false => ProgramStatement::Skip,
        };
        for index in (0..links).rev() {
            let next = variable(format!("t{}", index + 1));
            let assign = crate::kernel::program_assign(format!("t{index}"), next);
            body = ProgramStatement::seq(std::sync::Arc::new(body), std::sync::Arc::new(assign));
        }
        let store = ProgramStatement::Store {
            pointer: variable("to"),
            value: variable("t0"),
        };
        body = ProgramStatement::seq(std::sync::Arc::new(body), std::sync::Arc::new(store));
        crate::instrumentation::measure_deterministic_work(|| {
            moved(&body, &entry)
        })
    };
    let costs = [16, 64, 256].map(|links| {
        let (found, work) = search(links, true);
        assert!(!found.parts.is_empty() && found.assigned.is_empty(), "links={links}");
        let (other, unmoved) = search(links, false);
        assert_eq!(other, NewBlocksMoved::default(), "links={links}");
        work.max(unmoved)
    });
    assert!(
        costs.windows(2).all(|pair| pair[1] <= 6 * pair[0]),
        "the search grows faster than the body: {costs:?}"
    );
}

/// Parts stored through `stores` pointers the loop leaves alone, while the
/// function owns `ranges` other ranges. Each store is placed in its own cell, at
/// a cost linear in the stores and independent of what else is owned.
#[test]
fn placing_the_parts_a_loop_stores_is_linear_in_its_stores() {
    let block = Address::new(
        crate::kernel::primitives::AddressBase::Heap(996_320),
        crate::kernel::AddressOffset::constant(0),
    );
    let memory = SymbolicMemory::new()
        .with_heap_allocation_claim(block, AllocationSize::int32(4))
        .expect("a new allocation")
        .with_unnamed_new_block();
    let range = |id: usize| {
        MemoryRange::access(
            Address::symbolic(Variable(996_400 + id as u64)),
            ProgramType::Int32,
        )
    };
    let place = |stores: usize, ranges: usize| {
        let owned = (0..ranges).map(|id| ResourceFact::own(Resource::Memory(range(1_000 + id))));
        let mut entry = ExecutionState::new()
            .with_memory(memory.clone())
            .with_resource_context(ResourceContext::new().unchecked_with_facts(owned));
        let mut body = ProgramStatement::Skip;
        for id in 0..stores {
            let name = format!("p{id}");
            let pointer = crate::kernel::primitives::Pointer::new(
                range(id).base().clone(),
                ProgramType::Int32.ptr(),
            );
            entry = entry.with_local(&name, ProgramValue::Pointer(pointer));
            let store = ProgramStatement::Store {
                pointer: variable(&name),
                value: ProgramExpression::Load(Box::new(variable("p0"))),
            };
            body = ProgramStatement::seq(std::sync::Arc::new(body), std::sync::Arc::new(store));
        }
        let (found, work) =
            crate::instrumentation::measure_deterministic_work(|| moved(&body, &entry));
        assert!(!found.stored, "stores={stores}");
        let expected = (0..stores).map(range).collect::<Vec<_>>();
        assert_eq!(found.parts, expected);
        work
    };
    let by_stores = [16, 64, 256].map(|stores| place(stores, 16));
    assert!(
        by_stores.windows(2).all(|pair| pair[1] <= 6 * pair[0]),
        "placing grows faster than the stores: {by_stores:?}"
    );
    let by_ranges = [16, 64, 256].map(|ranges| place(16, ranges));
    assert!(
        by_ranges.iter().all(|work| *work == by_ranges[0]),
        "placing reads unrelated owned ranges: {by_ranges:?}"
    );
}
