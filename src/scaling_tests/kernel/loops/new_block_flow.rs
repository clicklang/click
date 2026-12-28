use super::*;
use crate::kernel::program_expression::variable;

/// A chain of locals, each assigned from the next and written so that a pass
/// moves a pointer one link: the pointer reaches the first of them, and memory,
/// in work linear in the body. A chain that starts at another pointer reaches
/// neither.
#[test]
fn following_a_new_block_through_a_loop_is_linear_in_the_body() {
    let block = Address::new(
        crate::kernel::primitives::AddressBase::Heap(996_300),
        crate::kernel::AddressOffset::constant(0),
    );
    let memory = SymbolicMemory::new()
        .with_heap_allocation_claim(block.clone(), AllocationSize::int32(4))
        .expect("a new allocation");
    let flow = |links: usize, source: Address| {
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
            let next = variable(&format!("z{}", index + 1));
            let assign = crate::kernel::program_assign(format!("z{index}"), next);
            body = ProgramStatement::seq(std::sync::Arc::new(body), std::sync::Arc::new(assign));
        }
        crate::instrumentation::measure_deterministic_work(|| {
            new_block_flow(&body, &entry, &BTreeSet::new(), None)
        })
    };
    let costs = [16, 64, 256].map(|links| {
        let (found, work) = flow(links, block.clone());
        assert!(found.stored, "links={links}");
        assert_eq!(found.assigned.len(), links);
        let (other, _) = flow(links, Address::symbolic(Variable(996_302)));
        assert_eq!(other, NewBlockFlow::default(), "links={links}");
        work
    });
    assert!(
        costs.windows(2).all(|pair| pair[1] <= 6 * pair[0]),
        "following a pointer grows faster than the body: {costs:?}"
    );
}
