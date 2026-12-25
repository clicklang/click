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
    memory.forget_written_padding(&start.offset_by_bytes(2), 1);
    assert_eq!(
        memory.unwritten_padding_in(&start, 8),
        Some(vec![(1, 3)]),
        "a gap is listed whole when any byte of it is unwritten"
    );
    assert!(!meets(&memory, &start.offset_by_bytes(3), 1));
    assert!(meets(&memory, &start.offset_by_bytes(2), 1));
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
fn a_loop_body_may_not_forget_a_written_gap() {
    let (mut head, start) = opened(None);
    head.write_padding(&start.offset_by_bytes(1), 1);
    let mut more = head.clone();
    more.write_padding(&start.offset_by_bytes(2), 1);
    assert!(more.keeps_written_padding_of(&head));
    let mut less = head.clone();
    less.forget_written_padding(&start.offset_by_bytes(1), 1);
    assert!(!less.keeps_written_padding_of(&head));
    assert!(head.keeps_written_padding_of(&less));
}

mod scaling_tests {
    use super::*;
    include!("../../scaling_tests/kernel/primitives/object_padding.rs");
}
