use super::*;

fn read_pointer(id: u64) -> Pointer {
    let memory = crate::kernel::intern_memory(SymbolicMemory::new());
    let cell = Address::symbolic(Variable(id));
    Pointer::from_read(
        Address::loaded_value(&memory, &cell),
        ProgramType::Int32Pointer,
        &memory,
        &cell,
    )
}

#[test]
fn a_full_pointer_equality_connects_a_read_bounds_to_owned_root_storage() {
    let _session = crate::kernel::VerificationSession::enter();
    let base = Address::new(AddressBase::Heap(981_000), AddressOffset::constant(0));
    let stored = Pointer::new(base.clone(), ProgramType::Int32Pointer);
    let read = read_pointer(981_001);
    let held = crate::kernel::test_terms::int32_literal_range(base.clone(), 0, 8);
    let before = PureFactContext::new().assume_condition_field(
        StoredConditionTerm::address_equal(&read.address().clone(), &base),
        true,
    );
    assert!(!before.access_provenance_match(read.access_provenance(), &held));
    let after = before.clone().assume_condition_field(
        StoredConditionTerm::reduced_pointer_equal(&read.clone(), &stored),
        true,
    );
    assert!(after.access_provenance_match(read.access_provenance(), &held));
    assert!(!before.access_provenance_match(read.access_provenance(), &held));
    let resources = ResourceContext::new().unchecked_with_fact(ResourceFact::own_memory(held));
    resources.synchronize_memory_equalities(&after);
    let required = ResourceFact::own_memory(
        crate::kernel::test_terms::int32_literal_range(read.address().clone(), 0, 8)
            .with_pointer_carrier(&read),
    );
    assert!(resources.satisfies_fact(&required, &after));
    assert!(
        resources
            .without_fact_incrementally(&required, &after)
            .is_some()
    );
}

#[test]
fn a_known_subobject_bounds_does_not_grant_root_storage_access() {
    let _session = crate::kernel::VerificationSession::enter();
    let base = Address::new(AddressBase::Heap(981_002), AddressOffset::constant(0));
    let bounded = Pointer::new(base.clone(), ProgramType::Int32Pointer)
        .with_bounds(Some(SubobjectBounds::constant(base.clone(), 4)));
    let read = read_pointer(981_003);
    let facts = PureFactContext::new().assume_condition_field(
        StoredConditionTerm::reduced_pointer_equal(&read.clone(), &bounded),
        true,
    );
    let held = crate::kernel::test_terms::int32_literal_range(base, 0, 8);
    assert!(facts.provenance_equal(read.provenance(), &held.provenance));
    assert!(
        !facts
            .equality_graph
            .bounds_owner_is_root(read.bounds_owner().unwrap())
    );
    assert!(!facts.access_provenance_match(read.access_provenance(), &held));
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/assumptions/root_bounds.rs");
}

#[test]
fn index_arithmetic_wraps_at_the_requested_width_without_exporting_the_result() {
    use crate::kernel::{
        KernelTermExport,
        MachineBinaryOp::{Add, Subtract},
        MachineIntegerType::{Int32, UInt64},
        test_terms as t,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let exports = KernelTermExport::machine_export_count();
    for (op, left, right, expected32, expected64) in [
        (Subtract, 0u64, 1u64, u32::MAX, u64::MAX),
        (Add, u32::MAX as u64, 1, 0, 1u64 << 32),
        (Add, u64::MAX, 1, 0, 0),
    ] {
        let words = [left, right].map(|n| t::int32_literal(n as u32));
        let narrow = index_binary(op, (&words[0]).into(), (&words[1]).into());
        let wide = [left, right].map(t::uint64_literal);
        let wide = wide_index_binary(op, (&wide[0]).into(), (&wide[1]).into());
        for (actual, format, bits) in [
            (narrow, Int32, u128::from(expected32)),
            (wide, UInt64, u128::from(expected64)),
        ] {
            assert_eq!(actual.ty(), format);
            assert_eq!(
                actual.operand_view().written_literal_bits(),
                Some((format, bits))
            );
            assert!(!actual.has_boxed_operand());
        }
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}
