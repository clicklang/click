use super::*;
use crate::kernel::functions::{
    representation_copy_cell_moves, transfer_representation_copy_cells,
};
use crate::kernel::test_terms::*;

fn heap_pointer(block: &str) -> Address {
    Address::new(AddressBase::from(block), AddressOffset::constant(0))
}

fn copy_arguments(destination: &Address, source: &Address, bytes: u32) -> Vec<ProgramValue> {
    vec![
        ProgramValue::typed_pointer(destination.clone(), ProgramType::UInt8.ptr()),
        ProgramValue::typed_pointer(source.clone(), ProgramType::UInt8.ptr()),
        crate::kernel::test_terms::int32_literal_value(bytes),
    ]
}

fn effect() -> RepresentationCopyEffect {
    RepresentationCopyEffect {
        destination_input: 1,
        source: RepresentationCopySource::RawView(0),
        destination_argument: 0,
        source_argument: 1,
        bytes_argument: 2,
    }
}

#[test]
fn representation_copy_transfers_a_fully_covered_cell() {
    let source = heap_pointer("copy-source");
    let destination = heap_pointer("copy-destination");
    let entry = SymbolicMemory::new().store(source.clone(), uint32_value(int32_literal(7)));

    let result = transfer_representation_copy_cells(
        &entry,
        &copy_arguments(&destination, &source, 4),
        SymbolicMemory::new(),
        effect(),
    );

    assert_eq!(
        result.known_value(&destination),
        Some(uint32_value(int32_literal(7)))
    );
}

/// Both cells are read at entry, so a shift by one cell in either direction
/// moves each value once.
#[test]
fn a_copy_between_overlapping_ranges_moves_the_entry_cells() {
    let slot = |index: u32| heap_pointer("overlapping-copy").offset_by_bytes(4 * index);
    let value = |value| uint32_value(int32_literal(value));
    for (source, destination) in [(0, 1), (1, 0)] {
        let entry = SymbolicMemory::new()
            .store(slot(source), value(7))
            .store(slot(source + 1), value(8));
        let result = transfer_representation_copy_cells(
            &entry,
            &copy_arguments(&slot(destination), &slot(source), 8),
            SymbolicMemory::new(),
            effect(),
        );
        assert_eq!(result.known_value(&slot(destination)), Some(value(7)));
        assert_eq!(result.known_value(&slot(destination + 1)), Some(value(8)));
    }
}

#[test]
fn a_copy_requires_the_whole_pointer_slot_and_preserves_its_declared_target() {
    let source = heap_pointer("source-slot");
    let destination = heap_pointer("destination-slot");
    let node = ProgramType::struct_type("node").ptr();
    let value = ProgramValue::typed_pointer(heap_pointer("node-object"), node);
    let entry = SymbolicMemory::new().store(source.clone(), value.clone());
    let copy = |bytes| {
        transfer_representation_copy_cells(
            &entry,
            &copy_arguments(&destination, &source, bytes),
            SymbolicMemory::new(),
            effect(),
        )
        .known_value(&destination)
    };
    for bytes in 0..node.byte_width() {
        assert_eq!(copy(bytes), None, "copy of {bytes} bytes");
    }
    assert_eq!(copy(node.byte_width()), Some(value));
}

#[test]
fn representation_copy_leaves_a_split_cell_unestablished() {
    let source = heap_pointer("split-source");
    let destination = heap_pointer("split-destination");
    let entry = SymbolicMemory::new().store(source.clone(), uint32_value(int32_literal(7)));

    let result = transfer_representation_copy_cells(
        &entry,
        &copy_arguments(&destination, &source, 2),
        SymbolicMemory::new(),
        effect(),
    );

    assert_eq!(result.known_value(&destination), None);
}

#[test]
fn representation_copy_leaves_an_untyped_source_unestablished() {
    let source = heap_pointer("untyped-source");
    let destination = heap_pointer("untyped-destination");

    let result = transfer_representation_copy_cells(
        &SymbolicMemory::new(),
        &copy_arguments(&destination, &source, 4),
        SymbolicMemory::new(),
        effect(),
    );

    assert_eq!(result.known_value(&destination), None);
}

fn cell(block: &str, index: u32) -> Address {
    Address::new(
        AddressBase::from(block),
        AddressOffset::constant(4 * i64::from(index)),
    )
}

fn cell_value(index: u32) -> ProgramValue {
    uint32_value(int32_literal(index))
}

fn source_with_cells(memory: SymbolicMemory, block: &str, cells: u32) -> SymbolicMemory {
    (0..cells).fold(memory, |memory, index| {
        memory.store(cell(block, index), cell_value(index))
    })
}

/// Measures the cell lookup of one transfer of `cells` four-byte cells and
/// checks that the complete transfer plants every copied cell.
///
/// The lookup is the transfer's own work. Planting each result is an ordinary
/// `SymbolicMemory::store`, whose cost belongs to the store primitive and has its
/// own regressions in `memory_scaling_tests`; the whole transfer's work is
/// reported in the failure messages.
fn copy_lookup_work(
    entry: &SymbolicMemory,
    memory: &SymbolicMemory,
    source: &str,
    destination: &str,
    cells: u32,
) -> (usize, usize) {
    let arguments = copy_arguments(&heap_pointer(destination), &heap_pointer(source), 4 * cells);
    let (moves, lookup_work) = crate::instrumentation::measure_deterministic_work(|| {
        representation_copy_cell_moves(entry, &arguments, effect())
    });
    assert_eq!(moves.len(), cells as usize);
    let (result, transfer_work) = crate::instrumentation::measure_deterministic_work(|| {
        transfer_representation_copy_cells(entry, &arguments, memory.clone(), effect())
    });
    for index in 0..cells {
        assert_eq!(
            result.known_value(&cell(destination, index)),
            Some(cell_value(index))
        );
    }
    (lookup_work, transfer_work)
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/tests/representation_copy_tests.rs");
}
