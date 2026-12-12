use super::*;
use crate::kernel::MemorySegment;
// Containment keys keep the domain, and interface liveness stays wide.
#[test]
fn wide_interface_and_memory_effect_readers_preserve_the_range_kind() {
    let base = Address::symbolic(Variable(984_600));
    let wide = crate::kernel::test_terms::uint64_range(
        base.clone(),
        crate::kernel::test_terms::uint64_literal(0),
        crate::kernel::test_terms::uint64_literal(1 << 33),
        4,
    );
    let resource = ResourceFact::own_memory(wide);
    let segment = MemorySegment::new(
        ProgramExpression::value(ProgramValue::pointer(base.clone())),
        crate::kernel::program_expression::uint64_literal(0),
        crate::kernel::program_expression::uint64_literal(1 << 33),
    );
    let spec = ResourceSpec::owned_memory(segment);
    let before = SymbolicMemory::new().with_block(base.base.clone(), 4);
    let state = ExecutionState::new().with_memory(before.clone());
    assert!(matches!(
        interface_resource_intrinsic_fact(&spec, &resource, &state),
        Some(Proposition::MemoryLoadable { wide: true, .. })
    ));
}
