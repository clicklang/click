// Scaling tests of `src/kernel/functions.rs` (module `aggregate_union_copy_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::test_terms::{int32_literal, int32_var, retained_uint32};

// A private argument copy must not manufacture read permission or turn
// an unwritten source object into an initialized parameter.
#[test]
fn aggregate_argument_reads_require_authority_and_initialization_and_scale() {
    for count in [4u32, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let source = Address::new(
            "aggregate-argument-source".into(),
            AddressOffset::constant(0),
        );
        let layout = AggregateLayout::new(
            count * 4,
            4,
            (0..count)
                .map(|i| AggregateField::new(format!("field_{i}"), i * 4, ProgramType::Int32))
                .collect(),
        );
        let parameters =
            [ProgramParameter::new("input", ProgramType::Int32.ptr())
                .with_aggregate_layout(layout)];
        let values = [ProgramValue::pointer(source.clone())];
        let assumptions = PureFactContext::new();
        let empty = SymbolicMemory::new().with_uninitialized_block(source.base.clone(), count * 4);
        let resources = ResourceContext::new().unchecked_with_fact(ResourceFact::own_memory(
            crate::kernel::test_terms::int32_width_range(source.clone(), 0, count * 4, 1),
        ));
        let unwritten = ExecutionState::new()
            .with_memory(empty.clone())
            .with_resource_context(resources.clone());
        assert!(matches!(
            aggregate_argument_read_refusal(&unwritten, &parameters, &values, &assumptions),
            Some(FunctionOutcome::UndefinedBehavior(
                UndefinedBehavior::UninitializedRead
            ))
        ));
        let mut memory = empty;
        for i in 0..count {
            memory = memory.store(source.offset_by_bytes(i * 4), int32(i));
        }
        let unreadable = ExecutionState::new().with_memory(memory);
        assert!(matches!(
            aggregate_argument_read_refusal(&unreadable, &parameters, &values, &assumptions),
            Some(FunctionOutcome::RuntimeError(
                RuntimeError::MissingResource { .. }
            ))
        ));
        let readable = unreadable.with_resource_context(resources);
        // Warm the resource index outside the measurement. The measured
        // field walk must grow with the selected aggregate, not its square.
        assert!(
            aggregate_argument_read_refusal(&readable, &parameters, &values, &assumptions)
                .is_none()
        );
        let (refusal, work) = crate::instrumentation::measure_deterministic_work(|| {
            aggregate_argument_read_refusal(&readable, &parameters, &values, &assumptions)
        });
        assert!(refusal.is_none());
        assert!(
            work <= count as usize * 128 + 128,
            "{count} fields: {work} work"
        );
    }
}

#[test]
fn unsigned_aggregate_array_copies_preserve_values_and_scale() {
    let mut samples = Vec::new();
    for count in [4u32, 1024, 1_000_000] {
        let _session = crate::kernel::VerificationSession::enter();
        let source = Address::new(
            "local:aggregate-array-source".into(),
            AddressOffset::constant(0),
        );
        let destination = Address::new(
            "local:aggregate-array-target".into(),
            AddressOffset::constant(0),
        );
        let layout = AggregateLayout::new(
            count * 4,
            4,
            vec![AggregateField::new(
                "words",
                0,
                ProgramType::UInt32.array(count),
            )],
        );
        let memory = SymbolicMemory::new()
            .with_block(source.base.clone(), count * 4)
            .with_block(destination.base.clone(), count * 4)
            .write_scalar_array_region(
                &source,
                ProgramType::UInt32,
                count,
                ProgramValue::UInt32(retained_uint32(int32_literal(7))),
                false,
                false,
                &PureFactContext::new(),
            )
            .unwrap();
        let (copied, work) = crate::instrumentation::measure_deterministic_work(|| {
            copy_aggregate_fields_checked(
                &crate::kernel::ProgramPoint::starting_at(&memory),
                &source,
                &destination,
                &layout,
            )
            .unwrap()
        });
        let last = destination.offset_by_bytes((count - 1) * 4);
        assert_eq!(
            copied.known_value(&last),
            Some(ProgramValue::UInt32(retained_uint32(int32_literal(7))))
        );
        let changed = copied.store(
            source.offset_by_bytes((count - 1) * 4),
            ProgramValue::UInt32(retained_uint32(int32_literal(9))),
        );
        assert_eq!(
            changed.known_value(&last),
            Some(ProgramValue::UInt32(retained_uint32(int32_literal(7))))
        );
        samples.push(work);
        // An unplaced store invalidates the compact source run and its
        // concrete last-lane override. The immutable copy is disjoint,
        // and every forgotten source byte remains initialized.
        let unplaced = source.offset_by_elements(
            crate::kernel::MachineOperandView::Shared(&int32_var(Variable(925_002))),
            4,
        );
        let (forgotten, work) = crate::instrumentation::measure_deterministic_work(|| {
            changed.without_possible_aliasing_cells(&unplaced, 4, &PureFactContext::new())
        });
        assert_eq!(forgotten.known_value(&source), None);
        assert_eq!(
            forgotten.known_value(&source.offset_by_bytes((count - 1) * 4)),
            None
        );
        assert!(forgotten.has_initialized_bytes_at(&source, count * 4));
        assert_eq!(
            forgotten.known_value(&last),
            Some(ProgramValue::UInt32(retained_uint32(int32_literal(7))))
        );
        samples.push(work);
        let (unknown, work) = crate::instrumentation::measure_deterministic_work(|| {
            copy_aggregate_fields_checked(
                &crate::kernel::ProgramPoint::starting_at(&forgotten),
                &source,
                &destination,
                &layout,
            )
            .unwrap()
        });
        assert!(unknown.known_value(&last).is_some());
        assert!(unknown.has_initialized_bytes_at(&destination, count * 4));
        samples.push(work);
        let uninitialized = SymbolicMemory::new()
            .with_block(source.base.clone(), count * 4)
            .with_block(destination.base.clone(), count * 4);
        assert_eq!(
            copy_aggregate_fields_checked(
                &crate::kernel::ProgramPoint::starting_at(&uninitialized),
                &source,
                &destination,
                &layout
            )
            .err(),
            Some(UndefinedBehavior::UninitializedRead)
        );
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] * 2 + 64),
        "{samples:?}"
    );
}

/// A union copy forgets the destination's cells through the block index:
/// cells of other blocks cost it nothing.
#[test]
fn union_copy_work_ignores_unrelated_blocks() {
    let mut samples = Vec::new();
    for unrelated in [1u32, 32, 1024] {
        let _session = crate::kernel::VerificationSession::enter();
        let source = SymbolicMemory::local_pointer("union-source");
        let destination = SymbolicMemory::local_pointer("union-destination");
        let layout = AggregateLayout::with_unions(
            8,
            8,
            vec![],
            vec![AggregateUnion::new(
                "u",
                0,
                8,
                vec![AggregateUnionField::new("number", 0, ProgramType::Int32)],
            )],
        );
        let mut memory = SymbolicMemory::new()
            .with_block(source.base.clone(), 8)
            .with_block(destination.base.clone(), 8)
            .store_union(source.clone(), ProgramType::Int32, int32(1))
            .store_union(destination.clone(), ProgramType::Int32, int32(2));
        for index in 0..unrelated {
            let other = SymbolicMemory::local_pointer(format!("other{index}"));
            memory = memory
                .with_block(other.base.clone(), 4)
                .store(other, int32(index));
        }
        let site = crate::kernel::ProgramPoint::starting_at(&memory);
        let (copied, work) = crate::instrumentation::measure_deterministic_work(|| {
            copy_aggregate_fields_checked(&site, &source, &destination, &layout).unwrap()
        });
        assert_eq!(
            copied.known_union_value(&destination, ProgramType::Int32),
            Some(int32(1))
        );
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 64),
        "{samples:?}"
    );
}
