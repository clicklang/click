use super::*;

fn indexed(start: &Address, stride: u32) -> Address {
    let index = crate::kernel::test_terms::int32_variable(71_002);
    start.offset_by_elements(MachineOperandView::Shared(&index), stride)
}

/// `struct { char c; int x; }`: three gap bytes after `c`.
fn record() -> ObjectPadding {
    ObjectPadding::outside_runs(8, [(4, 4), (0, 1)]).expect("a padded layout")
}

fn parameter(id: u64) -> Address {
    Address::symbolic(Variable(id))
}

fn opened(count: Option<u32>) -> (SymbolicMemory, Address) {
    let start = parameter(71_000);
    let memory = SymbolicMemory::new().with_object_padding(&start, count, &record());
    (memory, start)
}

fn meets(memory: &SymbolicMemory, at: &Address, width: u32) -> bool {
    memory.may_meet_unwritten_padding(at, width, Some(&PureFactContext::new()))
}

#[test]
fn gaps_are_what_the_fields_leave() {
    assert_eq!(&*record().gaps, &[(1, 3)]);
    assert_eq!(ObjectPadding::outside_runs(8, [(0, 4), (4, 4)]), None);
    let tail = ObjectPadding::outside_runs(16, [(0, 8), (8, 1)]).unwrap();
    assert_eq!(&*tail.gaps, &[(9, 7)]);
}

#[test]
fn only_gap_bytes_are_unwritten() {
    let (memory, start) = opened(Some(2));
    for byte in 0..16 {
        let at = start.offset_by_bytes(byte);
        assert_eq!(meets(&memory, &at, 1), matches!(byte % 8, 1..=3), "{byte}");
    }
    assert!(meets(&memory, &start, 4));
    assert!(!meets(&memory, &start.offset_by_bytes(4), 5));
    assert!(meets(&memory, &start.offset_by_bytes(4), 6));
    // Past the last object, and in another parameter's.
    assert!(!meets(&memory, &start.offset_by_bytes(17), 1));
    assert!(!meets(&memory, &parameter(71_001).offset_by_bytes(1), 1));
}

#[test]
fn an_index_of_whole_objects_keeps_an_access_in_its_field() {
    let (memory, start) = opened(None);
    let element = indexed(&start, 8);
    assert!(!meets(&memory, &element.offset_by_bytes(4), 4));
    assert!(meets(&memory, &element.offset_by_bytes(2), 1));
    // An index of bytes may land anywhere.
    let byte = indexed(&start, 1);
    assert!(meets(&memory, &byte, 1));
}

#[test]
fn a_write_counts_until_the_clause_is_opened_again() {
    let (mut memory, start) = opened(None);
    memory.write_padding(&start.offset_by_bytes(1), 1);
    assert!(!meets(&memory, &start.offset_by_bytes(1), 1));
    assert!(meets(&memory, &start.offset_by_bytes(1), 2));
    memory.write_padding(&start, 8);
    assert!(!meets(&memory, &start, 8));
    assert!(meets(&memory, &start.offset_by_bytes(9), 1));
    memory.write_padding(&start, 8);
    let memory = memory.with_object_padding(&start, None, &record());
    assert!(meets(&memory, &start.offset_by_bytes(1), 1));
}

#[test]
fn a_reopened_local_loses_only_its_padding_bytes() {
    let local = Address::new(
        AddressBase::from("local:record"),
        AddressOffset::constant(0),
    );
    let memory = SymbolicMemory::new()
        .with_initialized_object(&local, 8)
        .with_object_padding(&local, Some(1), &record());
    for byte in 0..8 {
        assert_eq!(
            memory.has_initialized_bytes_at(&local.offset_by_bytes(byte), 1),
            !matches!(byte, 1..=3),
            "{byte}"
        );
    }
    assert!(!memory.has_padded_objects());
}

#[test]
fn a_join_keeps_what_every_arm_wrote() {
    let (memory, start) = opened(None);
    let (mut left, mut right) = (memory.clone(), memory);
    left.write_padding(&start.offset_by_bytes(1), 2);
    right.write_padding(&start.offset_by_bytes(2), 2);
    let other = parameter(71_003);
    let right = right.with_object_padding(&other, None, &record());
    for (first, second) in [(&left, &right), (&right, &left)] {
        let mut joined = SymbolicMemory::new();
        Arc::make_mut(&mut joined.heap).padded_objects = join_padded_objects(
            &first.heap.padded_objects,
            std::iter::once(&second.heap.padded_objects),
        );
        let unwritten = |at: &Address| meets(&joined, at, 1);
        assert!(unwritten(&start.offset_by_bytes(1)));
        assert!(!unwritten(&start.offset_by_bytes(2)));
        assert!(unwritten(&start.offset_by_bytes(3)));
        assert!(unwritten(&other.offset_by_bytes(1)));
    }
}

#[test]
fn an_index_in_the_start_alone_moves_the_gaps_by_whole_objects() {
    let (memory, start) = opened(None);
    let moved = memory.with_object_padding(&indexed(&start, 8), Some(1), &record());
    for byte in 0..16 {
        let at = start.offset_by_bytes(byte);
        assert_eq!(meets(&moved, &at, 1), matches!(byte % 8, 1..=3), "{byte}");
    }
}

#[test]
fn objects_inside_a_named_run_share_its_record() {
    let (mut memory, start) = opened(Some(4));
    for object in 0..4 {
        memory.write_padding(&start.offset_by_bytes(8 * object + 1), 3);
    }
    let memory = memory.with_object_padding(&start.offset_by_bytes(16), Some(1), &record());
    let held = memory.heap.padded_objects.get(&start).expect("one record");
    assert_eq!(held.len(), 1);
    for object in 0..4 {
        let gap = start.offset_by_bytes(8 * object + 1);
        assert_eq!(meets(&memory, &gap, 3), object == 2);
    }
}

#[test]
fn an_indexed_local_loses_its_gaps_and_keeps_its_fields() {
    let start = SymbolicMemory::local_pointer("a");
    let at = indexed(&start, 8);
    let mut memory = SymbolicMemory::new();
    let record_of = &mut Arc::make_mut(&mut memory.heap).initialized;
    record_of.record(&start, 16);
    record_of.record(&at, 8);
    let memory = memory.with_object_padding(&at, Some(1), &record());
    let holds = |at: &Address, width| memory.heap.initialized.covers(at, width);
    for start in [&start, &start.offset_by_bytes(8), &at] {
        assert!(holds(start, 1));
        assert!(!holds(&start.offset_by_bytes(1), 1));
        assert!(!holds(&start.offset_by_bytes(3), 1));
        assert!(holds(&start.offset_by_bytes(4), 4));
    }
}

/// `indexed` with the facts `low <= i` and `i <= high`.
fn between(low: Option<i32>, high: Option<i32>) -> PureFactContext {
    use crate::kernel::test_terms::{int32_literal, int32_variable};
    let index = int32_variable(71_002);
    let at_most = |left: &KernelTerm, right: &KernelTerm| {
        Proposition::condition_is(
            StoredConditionTerm::machine_compare_views(
                MachineIntegerType::Int32,
                CompareRelation::LessEqual,
                [left, right].map(MachineOperandView::Shared),
            ),
            true,
        )
    };
    let mut assumptions = PureFactContext::new();
    if let Some(low) = low {
        assumptions = assumptions.assume_proposition(at_most(&int32_literal(low as u32), &index));
    }
    if let Some(high) = high {
        assumptions = assumptions.assume_proposition(at_most(&index, &int32_literal(high as u32)));
    }
    assumptions
}

#[test]
fn a_bounded_index_past_the_objects_meets_no_gap() {
    // `at[8 * i + 1]` is a gap byte of every object it lands in.
    let gap = |count, low, high| {
        let (memory, start) = opened(count);
        let at = indexed(&start, 8).offset_by_bytes(1);
        memory.may_meet_unwritten_padding(&at, 1, Some(&between(low, high)))
    };
    for (count, first) in [(1, 1), (3, 3)] {
        assert!(!gap(Some(count), Some(first), None));
        assert!(!gap(Some(count), Some(first), Some(9)));
        // The last object is still reached.
        assert!(gap(Some(count), Some(first - 1), Some(9)));
        // Before them all, or from there into the first.
        assert!(!gap(Some(count), None, Some(-1)));
        assert!(gap(Some(count), None, Some(0)));
        assert!(gap(Some(count), Some(-1), Some(9)));
        assert!(gap(Some(count), None, None));
    }
    // How many there are is not known.
    assert!(gap(None, Some(1), Some(9)));
}

#[test]
fn another_clauses_gaps_still_count() {
    let (memory, start) = opened(Some(1));
    let memory = memory.with_object_padding(&start.offset_by_bytes(24), Some(1), &record());
    let at = indexed(&start, 8).offset_by_bytes(1);
    let met = |low, high| {
        memory.may_meet_unwritten_padding(&at, 1, Some(&between(Some(low), Some(high))))
    };
    assert!(!met(1, 2));
    assert!(met(1, 3));
    assert!(met(3, 3));
    assert!(!met(4, 9));
}

/// `struct { char c; Option<u32> o; int x; }`: a gap, then a value whose bytes
/// are unknown at 4..12.
fn holder() -> ObjectPadding {
    let gaps = ObjectPadding::outside_runs(16, [(0, 1), (4, 8), (12, 4)]);
    ObjectPadding::with_opaque(gaps, 16, vec![(4, 8)]).expect("a padded layout")
}

fn unknown(memory: &SymbolicMemory, at: &Address, width: u32) -> bool {
    memory.may_meet_opaque_value(at, width, &PureFactContext::new())
}

#[test]
fn only_bytes_of_the_value_are_unknown() {
    let start = parameter(71_010);
    let memory = SymbolicMemory::new().with_object_padding(&start, Some(2), &holder());
    for byte in 0..32 {
        let at = start.offset_by_bytes(byte);
        assert_eq!(
            unknown(&memory, &at, 1),
            matches!(byte % 16, 4..=11),
            "{byte}"
        );
        assert_eq!(meets(&memory, &at, 1), matches!(byte % 16, 1..=3), "{byte}");
    }
    assert!(!unknown(&memory, &start.offset_by_bytes(12), 8));
    assert!(unknown(&memory, &start.offset_by_bytes(12), 9));
}

#[test]
fn a_layout_of_unknown_values_alone_has_no_gaps() {
    let values = ObjectPadding::with_opaque(None, 8, vec![(0, 8)]).unwrap();
    for count in [Some(1), Some(9), None] {
        assert_eq!(values.gaps_from(16, count), []);
    }
    assert_eq!(holder().gaps_from(16, Some(1)), [(17, 20)]);
}

/// `struct Box { int32 count; T value; uint8 last; Inner inner; }`, `count` at
/// offset 0 and the rest at `offsetof` terms.
fn generic_box(parameter: TypeParameterName) -> SymbolicLayoutName {
    let at_term = |name: &str, ty| SymbolicField::placed(name.into(), ty);
    SymbolicLayoutName::intern_fields(
        "padding::Box<T>",
        vec![
            SymbolicField {
                fixed_offset: Some(0),
                ..at_term("count", ProgramType::Int32)
            },
            at_term("value", ProgramType::Parameter(parameter)),
            at_term("last", ProgramType::UInt8),
            SymbolicField {
                field_type: None,
                ..at_term("inner", ProgramType::Int32)
            },
        ],
        0,
    )
}

fn field_of(start: &Address, layout: SymbolicLayoutName, field: u32) -> Address {
    let term = layout.offset_term(field);
    let displacement = scaled_index_offset(MachineOperandView::Shared(&term), 1, true, true);
    let offset = AddressOffset::add(start.offset.clone(), displacement);
    assert!(SymbolicLayoutName::field_displacement(&offset).is_some());
    start.with_offset(offset)
}

#[test]
fn a_plain_field_beside_an_unsized_value_is_known() {
    let _session = crate::kernel::VerificationSession::enter();
    let parameter_type = TypeParameterName::intern("T");
    let layout = generic_box(parameter_type);
    let start = parameter(71_040);
    let field = |index| field_of(&start, layout, index);
    let value = ProgramType::Parameter(parameter_type);
    let other = ProgramType::Parameter(TypeParameterName::intern("U"));
    let opened = |ty, at: &Address| {
        let mut memory = SymbolicMemory::new();
        memory.open_opaque_value(at, ty);
        memory
    };

    // One value in its own field.
    let one = opened(value, &field(1));
    assert!(unknown(&one, &field(1), 1));
    assert!(!unknown(&one, &start, 4));
    assert!(!unknown(&one, &field(2), 1));
    assert!(!unknown(&one, &field(3), 4));
    // Past a field, or past the fixed prefix, may be anywhere.
    assert!(unknown(&one, &field(2), 2));
    assert!(unknown(&one, &start, 5));
    assert!(unknown(&one, &field(2).offset_by_bytes(1), 1));
    // Another object of the layout says nothing.
    assert!(!unknown(&one, &parameter(71_041), 4));
    // A value of another type may run past the field it starts at.
    let long = opened(other, &field(1));
    assert!(unknown(&long, &field(2), 1));
    assert!(unknown(&long, &start, 4));

    // The whole struct: a value, and a field with fields of its own.
    let object = Some(UnsizedObject::Struct(layout));
    let whole = ObjectPadding::opaque_of_unknown_size(object);
    let whole = SymbolicMemory::new().with_object_padding(&start, None, &whole);
    assert!(!unknown(&whole, &start, 4));
    assert!(!unknown(&whole, &field(2), 1));
    assert!(unknown(&whole, &field(1), 1));
    assert!(unknown(&whole, &field(3), 1));
    // It holds the value already, and not one of another type.
    let facts = PureFactContext::new();
    let new = |ty, at: &Address| {
        let mut end = whole.clone();
        end.open_opaque_value(at, ty);
        end.unknown_values_since(&whole, &facts).count()
    };
    assert_eq!(new(value, &field(1)), 0);
    assert_eq!(new(other, &field(1)), 1);
    assert_eq!(new(other, &start), 1);

    // Several objects, or an unknown number: only what precedes them is known.
    let run = ObjectPadding::opaque_of_unknown_size(None);
    let run = SymbolicMemory::new().with_object_padding(&field(1), None, &run);
    assert!(unknown(&run, &field(2), 1));
}

#[test]
fn a_clause_claims_the_bytes_outside_its_own_values() {
    let holder = holder();
    for object in [0, 16] {
        let claimed = |offset, length| holder.claimed_bytes(object + offset, length);
        assert_eq!(claimed(0, 1), [(object, 1)]);
        assert_eq!(claimed(4, 8), []);
        assert_eq!(claimed(12, 4), [(object + 12, 4)]);
        assert_eq!(claimed(0, 16), [(object, 4), (object + 12, 4)]);
        assert_eq!(claimed(6, 8), [(object + 12, 2)]);
    }
}

#[test]
fn values_lie_only_in_values_at_the_same_place() {
    let start = parameter(71_011);
    let memory = SymbolicMemory::new().with_object_padding(&start, None, &holder());
    let shifted = ObjectPadding::with_opaque(None, 16, vec![(8, 8)]).unwrap();
    let wider = ObjectPadding::with_opaque(None, 16, vec![(0, 12)]).unwrap();
    assert!(memory.opaque_values_lie_in(&start, &holder()));
    assert!(!memory.opaque_values_lie_in(&start, &shifted));
    let one = SymbolicMemory::new().with_object_padding(&start, Some(1), &holder());
    assert!(one.opaque_values_lie_in(&start, &wider));
    assert!(!one.opaque_values_lie_in(&start, &shifted));
}

/// `memory` with a stored value of `width` unknown bytes at `start + offset`.
fn stored(memory: &SymbolicMemory, start: &Address, offset: u32, width: u32) -> SymbolicMemory {
    let mut memory = memory.clone();
    let name = format!("padding::Stored{width}");
    let ty = AlgebraicType::primitive(TypeApplication::new(name, vec![]));
    let layout = crate::kernel::ValueLayout {
        size: width,
        alignment: 1,
    };
    let _layouts = crate::kernel::ValueLayouts::new([(ty.clone(), layout)])
        .unwrap()
        .enter();
    let ty = ProgramType::Parameter(TypeParameterName::of(&ty));
    memory.open_opaque_value(&start.offset_by_bytes(offset), ty);
    memory
}

#[test]
fn stored_values_are_met_only_where_they_are() {
    // Overlapping values, in either order, and one at the object itself.
    for places in [
        vec![(4, 8), (16, 2)],
        vec![(4, 8), (6, 2), (20, 4)],
        vec![(6, 2), (4, 8), (3, 2)],
        vec![(4, 2), (4, 8)],
        vec![(4, 8), (4, 2)],
        vec![(0, 3), (3, 4)],
    ] {
        for start in [parameter(71_020), SymbolicMemory::local_pointer("held")] {
            let memory = places
                .iter()
                .fold(SymbolicMemory::new(), |memory, &(offset, width)| {
                    stored(&memory, &start, offset, width)
                });
            let each = places
                .iter()
                .map(|&(offset, width)| {
                    stored(&SymbolicMemory::new(), &start, offset, width)
                        .heap
                        .padded_objects
                        .clone()
                })
                .collect::<Vec<_>>();
            let mut joined = SymbolicMemory::new();
            Arc::make_mut(&mut joined.heap).padded_objects =
                join_padded_objects(&each[0], each[1..].iter());
            let other = parameter(71_021);
            let mut moved = SymbolicMemory::new();
            Arc::make_mut(&mut moved.heap).padded_objects =
                map_padded_objects(&memory.heap.padded_objects, |at| {
                    let offset = at.offset_from_base(&start).unwrap().as_const().unwrap();
                    other.offset_by_bytes(u32::try_from(offset).unwrap())
                });
            for byte in 0..28 {
                let expected = places
                    .iter()
                    .any(|&(offset, width)| (offset..offset + width).contains(&byte));
                let at = start.offset_by_bytes(byte);
                assert_eq!(unknown(&memory, &at, 1), expected, "{places:?} {byte}");
                assert_eq!(unknown(&joined, &at, 1), expected, "{places:?} {byte}");
                let at = other.offset_by_bytes(byte);
                assert_eq!(unknown(&moved, &at, 1), expected, "{places:?} {byte}");
            }
            // An index may land on any of them.
            assert!(unknown(&memory, &indexed(&start, 1), 1));
        }
    }
}

mod scaling_tests {
    use super::*;
    include!("../../scaling_tests/kernel/primitives/object_padding.rs");
}

fn known(memory: SymbolicMemory, start: &Address, bytes: u32) -> SymbolicMemory {
    memory.with_known_bytes(start, bytes, &PureFactContext::new())
}

#[test]
fn bytes_a_call_wrote_are_known_until_another_value_is_there() {
    let start = parameter(71_030);
    let at = |offset| start.offset_by_bytes(offset);
    let value = stored(&SymbolicMemory::new(), &start, 4, 8);
    let written = known(value.clone(), &at(4), 8);
    assert!(unknown(&value, &at(4), 1));
    assert!(!unknown(&written, &at(4), 8));
    // Part of the value leaves the rest, and parts add up.
    let part = known(value.clone(), &at(4), 5);
    assert!(!unknown(&part, &at(8), 1));
    assert!(unknown(&part, &at(8), 2));
    assert!(!unknown(&known(part.clone(), &at(9), 3), &at(4), 8));
    // The same value again, a clause over it, or one of unknown size before it.
    assert!(unknown(&stored(&written, &start, 4, 8), &at(4), 1));
    let clause = |objects: &ObjectPadding, start: &Address| {
        written.clone().with_object_padding(start, None, objects)
    };
    assert!(unknown(&clause(&holder(), &start), &at(4), 1));
    let endless = ObjectPadding::opaque_of_unknown_size(None);
    assert!(unknown(&clause(&endless, &start), &at(4), 1));
    // A value beside it leaves it known.
    assert!(!unknown(&stored(&written, &start, 12, 2), &at(4), 8));
    // Any other object may be this one by another name.
    assert!(unknown(
        &stored(&written, &parameter(71_031), 40, 8),
        &at(4),
        1
    ));
    assert!(unknown(&written.without_known_bytes(), &at(4), 1));
}

#[test]
fn a_join_knows_the_bytes_every_arm_knows() {
    let start = parameter(71_032);
    let value = stored(&SymbolicMemory::new(), &start, 0, 8);
    let first = known(value.clone(), &start, 6);
    let second = known(value.clone(), &start.offset_by_bytes(2), 6);
    let joined = |arms: &[&SymbolicMemory]| {
        let mut memory = value.clone();
        Arc::make_mut(&mut memory.heap).known_bytes = join_known_bytes(
            &arms[0].heap.known_bytes,
            arms[1..].iter().map(|arm| &arm.heap.known_bytes),
        );
        memory
    };
    for arms in [[&first, &second], [&second, &first]] {
        let both = joined(&arms);
        for byte in 0..8 {
            let at = start.offset_by_bytes(byte);
            assert_eq!(unknown(&both, &at, 1), !(2..6).contains(&byte), "{byte}");
        }
    }
    for arms in [[&first, &value], [&value, &first]] {
        assert!(unknown(&joined(&arms), &start, 1));
    }
    assert!(unknown(&joined(&[&first, &second, &value]), &start, 1));
}
