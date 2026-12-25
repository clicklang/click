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

/// Work of recording the members a copy's facts say are `defined`: none for a
/// written array whatever its length, and linear in the promised members.
#[test]
fn recording_defined_members_of_a_copy_scales_with_the_promises() {
    let source = Address::new(
        "local:defined-member-source".into(),
        AddressOffset::constant(0),
    );
    let defined = |memory: &SymbolicMemory, pointer: Address| Proposition::MemoryReadDefined {
        at: None,
        memory: memory.clone(),
        point: Default::default(),
        pointer,
        value_type: ProgramType::Int32,
    };
    let record = |memory: &SymbolicMemory, fields, count: u32, assumptions: &PureFactContext| {
        crate::instrumentation::measure_deterministic_work(|| {
            record_defined_members(
                memory.clone(),
                &crate::kernel::ProgramPoint::starting_at(memory),
                &source,
                &AggregateLayout::new(count * 4, 4, fields),
                assumptions,
            )
        })
    };
    let written = [4u32, 1024, 1_000_000].map(|count| {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = SymbolicMemory::new()
            .with_block(source.base.clone(), count * 4)
            .with_initialized_object(&source, count * 4);
        let other = Address::symbolic(Variable(926_000));
        let facts = PureFactContext::new().assume_proposition(defined(&memory, other));
        let words = AggregateField::new("words", 0, ProgramType::Int32.array(count));
        record(&memory, vec![words], count, &facts).1
    });
    assert!(
        written.iter().all(|work| *work <= written[0]),
        "{written:?}"
    );
    let promised = [16u32, 32, 64, 128].map(|count| {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = SymbolicMemory::new().with_block(source.base.clone(), count * 4);
        let mut facts = PureFactContext::new();
        // The last member has no promise, so it stays unwritten.
        for index in 0..count - 1 {
            facts = facts.assume_proposition(defined(&memory, source.offset_by_bytes(index * 4)));
        }
        let fields = (0..count)
            .map(|index| AggregateField::new(format!("f{index}"), index * 4, ProgramType::Int32))
            .collect();
        let (recorded, work) = record(&memory, fields, count, &facts);
        assert!(recorded.has_initialized_bytes_at(&source, (count - 1) * 4));
        assert!(!recorded.has_initialized_bytes_at(&source, count * 4));
        work
    });
    for work in promised.windows(2) {
        assert!(work[1] <= 2 * work[0] + 8, "{promised:?}");
    }
}

/// Whether a struct copy reads unwritten bytes is asked of the recorded
/// ranges of an array member, not of its elements, up to the first element
/// that is unwritten.
#[test]
fn uninitialized_aggregate_copy_check_does_not_grow_with_the_array() {
    let element = ProgramType::UInt8;
    let mut samples = Vec::new();
    for count in [64u32, 4096, 1 << 20, 2_200_000_000] {
        let _session = crate::kernel::VerificationSession::enter();
        let layout = AggregateLayout::new(
            count,
            1,
            vec![AggregateField::new("bytes", 0, element.array(count))],
        );
        let ask = |memory: &SymbolicMemory, source: &Address| {
            crate::instrumentation::measure_deterministic_work(|| {
                aggregate_copy_reads_uninitialized(memory, source, &layout)
            })
        };
        // A global nothing records as unwritten, beside an unwritten local.
        let global = Address::new("global:copied".into(), AddressOffset::constant(0));
        let local = Address::new("local:copied".into(), AddressOffset::constant(0));
        let unwritten = SymbolicMemory::new().with_uninitialized_block(local.base.clone(), count);
        let (reads_global, global_work) = ask(&unwritten, &global);
        assert!(!reads_global, "{count}");
        // A local with no byte written, every byte, and all but the last.
        let (reads_none, none_work) = ask(&unwritten, &local);
        assert!(reads_none, "{count}");
        let written = unwritten.clone().with_initialized_object(&local, count);
        let (reads_written, written_work) = ask(&written, &local);
        assert!(!reads_written, "{count}");
        let partly = unwritten.with_initialized_object(&local, count - 1);
        let (reads_last, last_work) = ask(&partly, &local);
        assert!(reads_last, "{count}");
        samples.push([global_work, none_work, written_work, last_work]);
    }
    assert!(
        samples.iter().all(|work| *work == samples[0]),
        "{samples:?}"
    );
    assert!(samples[0].iter().all(|work| *work <= 256), "{samples:?}");
}

/// A struct copy moves an array member of any type a range write supports as
/// one range, whether or not its source caches values.
#[test]
fn aggregate_array_copies_of_every_range_type_do_not_grow_with_the_array() {
    for element in [ProgramType::UInt8, ProgramType::Int32, ProgramType::UInt32] {
        let mut samples = Vec::new();
        for count in [16u32, 4096, 1 << 18] {
            let _session = crate::kernel::VerificationSession::enter();
            let bytes = count * element.byte_width();
            let layout = AggregateLayout::new(
                bytes,
                element.byte_width(),
                vec![AggregateField::new("items", 0, element.array(count))],
            );
            let source = Address::new("global:copied".into(), AddressOffset::constant(0));
            let target = Address::new("local:range-target".into(), AddressOffset::constant(0));
            let memory = SymbolicMemory::new()
                .with_block(source.base.clone(), bytes)
                .with_block(target.base.clone(), bytes);
            let point = crate::kernel::ProgramPoint::starting_at(&memory);
            let (copied, work) = crate::instrumentation::measure_deterministic_work(|| {
                copy_aggregate_fields_checked(&point, &source, &target, &layout).unwrap()
            });
            let last = target.offset_by_bytes(bytes - element.byte_width());
            assert!(copied.known_value(&last).is_some(), "{element:?} {count}");
            assert!(copied.has_initialized_bytes_at(&target, bytes));
            samples.push(work);
        }
        assert!(
            samples.iter().all(|work| *work == samples[0]),
            "{element:?}: {samples:?}"
        );
    }
}
