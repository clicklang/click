use super::*;
use crate::kernel::test_terms::{int32_literal, int32_value, uint64_literal, uint64_value};
use crate::kernel::{MachineBinaryOp as Op, MachineIntegerType as M, MachineOperandView as V};

fn sum(format: M, left: KernelTerm, right: KernelTerm) -> KernelTerm {
    KernelTerm::machine_binary_folded(format, Op::Add, [V::Shared(&left), V::Shared(&right)])
}
fn number(format: M, n: u128) -> KernelTerm {
    match format {
        M::Int32 => int32_literal(n as u32),
        M::UInt64 => uint64_literal(n as u64),
        _ => unreachable!(),
    }
}
fn stored(format: M, value: KernelTerm) -> ProgramValue {
    match format {
        M::Int32 => int32_value(value),
        M::UInt64 => uint64_value(value),
        _ => unreachable!(),
    }
}
/// The selected read of `kind` at `pointer` in `site`'s memory, observed at
/// `format`, as a typed producer builds it (recording the read's width).
fn canonical_read(format: M, site: &ProgramPoint, pointer: Address, kind: LoadKind) -> KernelTerm {
    KernelTerm::from_owned_machine_read(
        format,
        crate::kernel::canonical_read_at(site, &pointer, kind),
    )
}
fn equal(graph: &EqualityGraph, format: M, left: &KernelTerm, right: &KernelTerm) -> bool {
    match format {
        M::Int32 => graph.are_int32_equal(left, right),
        M::UInt64 => graph.are_uint64_equal(left, right),
        _ => unreachable!(),
    }
}

#[test]
fn compound_read_queries_require_explicit_equations() {
    let _session = crate::kernel::VerificationSession::enter();
    for format in [M::Int32, M::UInt64] {
        let slot = Address::new("compound-slot".into(), AddressOffset::constant(0));
        let value = stored(format, number(format, 7));
        let memory = intern_memory(SymbolicMemory::new().store(slot.clone(), value.clone()));
        let kind = LoadKind::of_value(&value).unwrap();
        // Reads built as a typed producer builds them, which records the
        // read's own width.
        let read = canonical_read(format, &ProgramPoint::at(&memory), slot.clone(), kind);
        let expression = sum(format, read.clone(), number(format, 3));
        let expected = number(format, 10);
        let empty = PureFactContext::new();
        assert!(
            !equal(&empty.equality_graph, format, &expression, &expected),
            "{format:?}: compound query imported a cached value"
        );
        let equation =
            crate::kernel::memory_history::store_value_equation(memory.memory(), &slot, &value)
                .unwrap();
        let facts = empty.clone().assume_proposition(equation);
        assert!(
            equal(&facts.equality_graph, format, &expression, &expected),
            "{format:?}: explicit equation"
        );
        assert!(!equal(
            &empty.equality_graph,
            format,
            &expression,
            &expected
        ));
        let alias = Address::symbolic(Variable(989101));
        let through_alias = sum(
            format,
            canonical_read(format, &ProgramPoint::at(&memory), alias.clone(), kind),
            number(format, 3),
        );
        assert!(!equal(
            &facts.equality_graph,
            format,
            &through_alias,
            &expected
        ));
        let facts =
            facts.assume_condition_field(StoredConditionTerm::address_equal(&slot, &alias), true);
        assert!(equal(
            &facts.equality_graph,
            format,
            &through_alias,
            &expected
        ));
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/equality_graph/compound_read_tests.rs");
}
