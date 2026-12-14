//! The byte view of integer cells.
//!
//! SymbolicMemory keeps typed cells, not bytes. A one-byte C access that lands inside
//! a wider integer cell, rather than on a cell of its own, still has a defined
//! meaning once the target's byte order is known: under little-endian order,
//! byte `k` of an integer object holds bits `8k .. 8k + 8` of its value. This
//! module is the only place that meaning is written down.
//!
//! The view is deliberately narrow:
//!
//! - only a C execution access of width one, at a constant offset, inside an
//!   integer cell at a constant offset of the same block;
//! - only under [`ByteOrder::Little`] installed from the execution
//!   environment; with no installed order, or under `Big`, there is no view;
//! - never for a pointer, float, or `_Bool` cell. A pointer's bytes are
//!   opaque, which is what keeps a pointer rebuilt from bytes refused.
//!
//! The containing cell is found with a bounded range query over the at most
//! seven constant offsets below the access in its own block, so the lookup
//! does work independent of every other cell in memory.

use super::*;

/// The widest integer cell, in bytes. A containing cell starts at most this
/// many bytes minus one below the accessed byte.
const WIDEST_INTEGER_CELL_BYTES: i64 = 8;

/// Recover a retained byte without treating partial values as byte cells.
pub(in crate::kernel) fn known_integer_byte(
    memory: &SymbolicMemory,
    pointer: &Address,
    byte_order: Option<ByteOrder>,
) -> Option<crate::kernel::RetainedUInt8> {
    if let Some(value) = memory.cells.get(pointer) {
        match value {
            ProgramValue::UInt8(bits) => return Some(bits.clone()),
            ProgramValue::Int8(bits) => {
                return crate::kernel::RetainedUInt8::from_exact_root(&cast(
                    MachineIntegerType::Int8,
                    MachineIntegerType::UInt8,
                    bits.operand_root(),
                ));
            }
            _ => {}
        }
    }
    let cell = containing_integer_cell(memory, pointer, byte_order)?;
    retained_integer_cell_byte(&cell.value, cell.byte)
}

pub(in crate::kernel) fn mask_byte(
    value: crate::kernel::RetainedUInt8,
    mask: u8,
) -> crate::kernel::RetainedUInt8 {
    use MachineIntegerType::{UInt8, UInt32};
    if mask == u8::MAX {
        return value;
    }
    let word = cast(UInt8, UInt32, value.operand_root());
    let bits = word_op(
        UInt32,
        MachineBinaryOp::BitwiseAnd,
        &word,
        &literal(UInt32, u32::from(mask)),
    );
    retained_byte(&cast(UInt32, UInt8, &bits))
}

pub(super) fn merge_byte_bits(
    left: crate::kernel::RetainedUInt8,
    right: crate::kernel::RetainedUInt8,
) -> crate::kernel::RetainedUInt8 {
    use MachineIntegerType::{UInt8, UInt32};
    let left = cast(UInt8, UInt32, left.operand_root());
    let right = cast(UInt8, UInt32, right.operand_root());
    let word = word_op(UInt32, MachineBinaryOp::BitwiseOr, &left, &right);
    retained_byte(&cast(UInt32, UInt8, &word))
}

/// `source` `operand` converted to `destination` as C converts it, folded.
fn cast(
    source: MachineIntegerType,
    destination: MachineIntegerType,
    operand: &KernelTerm,
) -> KernelTerm {
    KernelTerm::machine_cast_folded(
        crate::kernel::MachineCastSpelling::Generic,
        source,
        destination,
        MachineOperandView::Shared(operand),
    )
}

/// `left op right` at `format`, folded.
fn word_op(
    format: MachineIntegerType,
    op: MachineBinaryOp,
    left: &KernelTerm,
    right: &KernelTerm,
) -> KernelTerm {
    KernelTerm::machine_binary_folded(
        format,
        op,
        [
            MachineOperandView::Shared(left),
            MachineOperandView::Shared(right),
        ],
    )
}

/// The `format` literal `bits`.
fn literal(format: MachineIntegerType, bits: u32) -> KernelTerm {
    KernelTerm::written_machine_literal(format, bits.into())
}

/// The `uint8` value of a byte this module built.
fn retained_byte(root: &KernelTerm) -> crate::kernel::RetainedUInt8 {
    crate::kernel::RetainedUInt8::from_exact_root(root).expect("a built byte")
}

/// The `uint32` value of a 32-bit word this module assembled.
fn uint32_word(root: &KernelTerm) -> Option<crate::kernel::RetainedUInt32> {
    crate::kernel::RetainedUInt32::from_exact_root(&KernelTerm::written_machine_operand_view(
        MachineIntegerType::UInt32,
        MachineOperandView::Shared(root),
    ))
}

/// `assembled | (bits << 8 * byte)` at `int32`: one byte of a
/// little-endian word placed over the bytes before it.
fn place_byte(assembled: &KernelTerm, bits: &KernelTerm, byte: u32) -> KernelTerm {
    let int32 = MachineIntegerType::Int32;
    // The byte's position is representation, not C arithmetic: the shift
    // wraps into the sign bit, and shifting by zero is the byte itself.
    let count = 8 * byte;
    let shifted = match MachineOperandView::Shared(bits).written_literal_bits() {
        Some((_, value)) => literal(int32, (value as u32).wrapping_shl(count)),
        None if count == 0 => bits.clone(),
        None => KernelTerm::machine_binary_shared(
            int32,
            MachineBinaryOp::ShiftLeft,
            [bits.clone(), literal(int32, count)],
        ),
    };
    word_op(int32, MachineBinaryOp::BitwiseOr, assembled, &shifted)
}

/// A completed byte output for a declared uint32 relates its word and bytes.
/// The equation names only the selected output state; initialization and
/// authority come from the checked output transfer, not from this equation.
pub(in crate::kernel) fn declared_uint32_read_representation(
    point: &ProgramPoint,
    pointer: &Address,
    byte_order: Option<ByteOrder>,
) -> Option<Proposition> {
    if byte_order != Some(ByteOrder::Little) || pointer.offset.as_const() != Some(0) {
        return None;
    }
    crate::instrumentation::record_deterministic_work(1);
    let seen_memory = point.seen_memory();
    let memory = seen_memory.memory();
    let declaration = memory.blocks.get(&pointer.base)?;
    if declaration.declared_scalar_type != Some(ProgramType::UInt32)
        || declaration.constant_size() != Some(4)
        || memory.is_ended_local_address(pointer)
    {
        return None;
    }
    let value = super::memory_loads::canonical_cell_read(point, pointer, ProgramType::UInt32);
    let value = KernelTerm::from_owned_machine_read(MachineIntegerType::UInt32, value);
    let mut assembled = literal(MachineIntegerType::Int32, 0);
    for byte in 0..4 {
        crate::instrumentation::record_deterministic_work(1);
        let read = super::memory_loads::canonical_cell_read(
            point,
            &pointer.offset_by_bytes(byte),
            ProgramType::UInt8,
        );
        let bits = byte_word(&ProgramValue::UInt8(
            crate::kernel::RetainedUInt8::from_unselected_read(read),
        ))?;
        assembled = place_byte(&assembled, &bits, byte);
    }
    Some(Proposition::condition_is(
        StoredConditionTerm::written_machine_comparison_with_raw_reads(
            MachineIntegerType::UInt32,
            CompareRelation::Equal,
            [
                MachineOperandView::Shared(&value),
                MachineOperandView::Shared(&assembled),
            ],
        ),
        true,
    ))
}

/// Assemble the logical read of one declared word from complete indexed
/// byte writes. Its term is the ordinary Click byte expression, with each
/// byte naming its own version. The access itself has its own obligations.
pub(in crate::kernel) fn indexed_uint32_byte_read(
    point: &ProgramPoint,
    pointer: &Address,
    byte_order: Option<ByteOrder>,
) -> Option<(ProgramValue, ExecutionFacts)> {
    if byte_order != Some(ByteOrder::Little)
        || !matches!(pointer.offset.view(), OffsetView::Constant(0))
        || point.seen_memory().memory().is_ended_local_address(pointer)
    {
        return None;
    }
    // This is the original declared storage, not a cast of a byte buffer.
    let seen_memory = point.seen_memory();
    let declaration = seen_memory.memory().blocks.get(&pointer.base)?;
    if declaration.declared_scalar_type != Some(ProgramType::UInt32)
        || declaration.constant_size() != Some(4)
    {
        return None;
    }
    let mut facts = ExecutionFacts::new();
    let mut packed = literal(MachineIntegerType::Int32, 0);
    for byte in 0..4 {
        crate::instrumentation::record_deterministic_work(1);
        let address = pointer.offset_by_bytes(byte);
        let version = point.indexed_integer_version(&address, LoadKind::UInt8)?;
        let path = super::memory_loads::evaluate_indexed_read(
            version,
            point,
            address,
            ProgramType::UInt8,
            facts,
            Vec::new(),
        );
        let ExpressionOutcome::Value(value) = path.outcome else {
            unreachable!("indexed byte read");
        };
        facts = path.facts;
        packed = place_byte(&packed, &byte_word(&value)?, byte);
    }
    Some((ProgramValue::UInt32(uint32_word(&packed)?), facts))
}

/// Completes an automatic uint32 object's representation when this character
/// store supplies its last missing byte. Its declaration, not the requested
/// load type or the allocation's size, selects the object being initialized.
/// Four exact initialized character cells suffice; partial representations,
/// untyped storage, other scalar kinds and other byte orders do not.
///
/// This is the same checked store normalization as updating a byte of an
/// existing integer cell: the resulting typed cell replaces the byte cells,
/// and the ordinary store transition invalidates overlapping cached values.
pub(in crate::kernel) fn assemble_declared_uint32_after_byte_store(
    memory: &SymbolicMemory,
    pointer: &Address,
    stored: &ProgramValue,
    byte_order: Option<ByteOrder>,
) -> Option<(Address, ProgramValue)> {
    if byte_order != Some(ByteOrder::Little) {
        return None;
    }
    let offset = pointer.offset.as_const()?;
    if !(0..4).contains(&offset) {
        return None;
    }
    crate::instrumentation::record_deterministic_work(1);
    let declaration = memory.blocks.get(&pointer.base)?;
    if declaration.declared_scalar_type != Some(ProgramType::UInt32)
        || declaration.constant_size() != Some(4)
        || memory.is_ended_local_address(pointer)
    {
        return None;
    }
    let as_byte = byte_word;
    let incoming = as_byte(stored)?;
    let start = pointer.with_offset(AddressOffset::constant(0));
    let mut assembled = literal(MachineIntegerType::Int32, 0);
    for byte in 0..4 {
        crate::instrumentation::record_deterministic_work(1);
        let bits = if byte == offset {
            incoming.clone()
        } else {
            as_byte(&memory.cells.get(&start.offset_by_bytes(byte as u32))?)?
        };
        assembled = place_byte(&assembled, &bits, byte as u32);
    }
    Some((start, ProgramValue::UInt32(uint32_word(&assembled)?)))
}

/// The 32-bit word of a stored byte, `0..=255`: the zero extension of its
/// eight bits, `uint8` read directly and `int8` through its conversion to
/// `uint8`. `None` for a value that is not a byte.
fn byte_word(value: &ProgramValue) -> Option<KernelTerm> {
    use crate::kernel::MachineIntegerType as Ty;
    let byte = match value {
        ProgramValue::UInt8(bits) => bits.operand_root().clone(),
        ProgramValue::Int8(bits) => cast(Ty::Int8, Ty::UInt8, bits.operand_root()),
        _ => return None,
    };
    Some(cast(Ty::UInt8, Ty::Int32, &byte))
}

/// An integer cell that contains a one-byte access without starting at it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::kernel) struct ContainingIntegerCell {
    /// The cell's own address, `(block, const o')`.
    pub(in crate::kernel) pointer: Address,
    /// The cell's value, an integer variant wider than one byte.
    pub(in crate::kernel) value: ProgramValue,
    /// Which byte of the cell's representation the access names, `o - o'`.
    pub(in crate::kernel) byte: u32,
}

/// The byte width of an integer cell, or `None` for a cell with no byte view.
fn integer_cell_width(value_type: ProgramType) -> Option<u32> {
    match value_type {
        ProgramType::Int8 | ProgramType::UInt8 => Some(1),
        ProgramType::Int16 | ProgramType::UInt16 => Some(2),
        ProgramType::Int32 | ProgramType::UInt32 => Some(4),
        ProgramType::Int64 | ProgramType::UInt64 => Some(8),
        _ => None,
    }
}

/// The integer cell that contains the byte at `pointer`, when the byte order
/// gives it a byte view.
///
/// The containing cell starts at `(block, const o')` with
/// `o' <= o < o' + w` and `w > 1`. Returns `None` for any order other than an
/// installed little-endian one, a symbolic offset, a one-byte cell at
/// `pointer` (that cell, not a byte view, is what the access names), no
/// overlapping cell, or an overlapping cell with no byte view (pointer,
/// float, `_Bool`).
pub(in crate::kernel) fn containing_integer_cell(
    memory: &SymbolicMemory,
    pointer: &Address,
    byte_order: Option<ByteOrder>,
) -> Option<ContainingIntegerCell> {
    if byte_order != Some(ByteOrder::Little) {
        return None;
    }
    let OffsetView::Constant(offset) = pointer.offset.view() else {
        return None;
    };
    crate::instrumentation::record_deterministic_work(1);
    // A cell at the access's own address is the containing cell when it is
    // a wider integer (byte 0). A one-byte cell there is the access's own
    // cell, which the exact rules read and write; a cell with no byte view
    // is refused.
    if let Some(value) = memory.cells.get_retained(pointer) {
        return (integer_cell_width(value.program_type())? > 1).then(|| ContainingIntegerCell {
            pointer: pointer.clone(),
            value: value.into_native(),
            byte: 0,
        });
    }
    let lowest = offset.checked_sub(WIDEST_INTEGER_CELL_BYTES - 1)?;
    // There are at most seven possible starts. Exact lookups use the
    // concrete and run indexes without materializing the logical cell map.
    for cell_offset in (lowest..offset).rev() {
        let cell_pointer = pointer.with_offset(AddressOffset::constant(cell_offset));
        crate::instrumentation::record_deterministic_work(1);
        let Some(value) = memory.cells.get(&cell_pointer) else {
            continue;
        };
        let width = integer_cell_width(value.program_type());
        let reach =
            width.unwrap_or_else(|| crate::kernel::reasoning::cell_access_byte_width(&value));
        let byte = (offset - cell_offset) as u32;
        if reach <= byte {
            continue;
        }
        // The nearest overlapping cell decides. A cell without a byte view
        // refuses the access rather than letting a farther cell answer.
        width?;
        return Some(ContainingIntegerCell {
            pointer: cell_pointer,
            value,
            byte,
        });
    }
    None
}

/// Byte `byte` of an integer cell's little-endian representation, as the
/// `unsigned char` it is: the conversion to `uint8` of `v >> 8k`, a native
/// 8-bit term. A 16-bit value is read through its 32-bit widening, whose
/// low sixteen bits are its representation whatever its signedness.
pub(in crate::kernel) fn integer_cell_byte(value: &ProgramValue, byte: u32) -> Option<KernelTerm> {
    use crate::kernel::MachineIntegerType as Ty;
    let value = value.numeric_value();
    let width = integer_cell_width(value.program_type())?;
    if byte >= width {
        return None;
    }
    let shift = 8 * byte;
    let word = |term: KernelTerm| {
        let shifted = if shift == 0 {
            term
        } else {
            word_op(
                Ty::UInt32,
                MachineBinaryOp::ShiftRight,
                &term,
                &literal(Ty::UInt32, shift),
            )
        };
        cast(Ty::UInt32, Ty::UInt8, &shifted)
    };
    let (format, operand) = value.written_integer_operand()?;
    let operand = KernelTerm::written_machine_operand_view(format, operand);
    Some(match value {
        ProgramValue::Int16(_) | ProgramValue::UInt16(_) => {
            word(cast(format, Ty::UInt32, &operand))
        }
        ProgramValue::Int32(_) | ProgramValue::UInt32(_) => word(operand),
        ProgramValue::Int64(_) | ProgramValue::UInt64(_) => {
            let bits = if format == Ty::Int64 {
                KernelTerm::machine_cast_folded(
                    crate::kernel::MachineCastSpelling::UInt64FromInt64,
                    Ty::Int64,
                    Ty::UInt64,
                    MachineOperandView::Shared(&operand),
                )
            } else {
                operand
            };
            let shifted = if shift == 0 {
                bits
            } else {
                word_op(
                    Ty::UInt64,
                    MachineBinaryOp::ShiftRight,
                    &bits,
                    &literal(Ty::UInt64, shift),
                )
            };
            cast(Ty::UInt64, Ty::UInt8, &shifted)
        }
        _ => return None,
    })
}

fn retained_integer_cell_byte(
    value: &ProgramValue,
    byte: u32,
) -> Option<crate::kernel::RetainedUInt8> {
    use crate::kernel::{KernelTerm, MachineBinaryOp, MachineIntegerType as Ty, RetainedUInt8};
    if let ProgramValue::UInt64(word) = value.numeric_value()
        && byte < 8
    {
        let shifted = if byte == 0 {
            Some(word.clone())
        } else {
            word.clone()
                .operator_binary(
                    MachineBinaryOp::ShiftRight,
                    KernelTerm::machine_word(Ty::UInt64, u128::from(8 * byte)),
                )
                .ok()
        };
        if let Some(shifted) = shifted
            && shifted.operand_root().is_shared_machine_operand()
            && let Some(byte) = RetainedUInt8::from_exact_root(
                &shifted
                    .operand_root()
                    .checking_machine_cast(Ty::UInt64, Ty::UInt8),
            )
        {
            return Some(byte);
        }
    }
    RetainedUInt8::from_exact_root(&integer_cell_byte(value, byte)?)
}

/// The value a one-byte load of `value_type` reads from byte `byte` of an
/// integer cell. An `unsigned char` reads the byte; a `signed char` reads its
/// two's-complement reading, which is decided here only for a constant
/// byte; a symbolic signed byte view is refused, as before native bytes.
pub(in crate::kernel) fn byte_view_load_value(
    cell: &ContainingIntegerCell,
    value_type: ProgramType,
) -> Option<ProgramValue> {
    use crate::kernel::MachineIntegerType as Ty;
    let byte = retained_integer_cell_byte(&cell.value, cell.byte)?;
    match value_type {
        ProgramType::UInt8 => Some(ProgramValue::UInt8(byte)),
        ProgramType::Int8 => {
            let bits = byte
                .operand_view()
                .written_literal()?
                .constant_at(Ty::UInt8)?
                .bits();
            Some(ProgramValue::Int8(crate::kernel::RetainedInt8::literal(
                bits,
            )))
        }
        _ => None,
    }
}

/// The integer cell `cell` after a one-byte store of `stored` at its byte
/// `cell.byte`, under little-endian order:
/// `(v & !(0xFF << 8k)) | (zext(b) << 8k)`, in the cell's own variant.
///
/// An `int16_t` or `int64_t` cell is updated only when both the cell and the
/// byte are constants: its term would otherwise need a sign extension (16-bit)
/// or a signed shift into the sign bit (64-bit) that no term operation states.
/// `None` leaves the store to forget the cell, as it did before this view.
pub(in crate::kernel) fn integer_cell_with_byte(
    cell: &ContainingIntegerCell,
    stored: &ProgramValue,
) -> Option<ProgramValue> {
    let width = integer_cell_width(cell.value.program_type())?;
    if width <= 1 || cell.byte >= width {
        return None;
    }
    let shift = 8 * cell.byte;
    // `byte < width <= 8`, so the 64-bit shift is in range; the 32-bit mask
    // is only used by cells of at most four bytes, where it is too.
    let mask32 = !0xFFu32.checked_shl(shift).unwrap_or(0);
    let mask64 = !(0xFFu64 << shift);
    use crate::kernel::MachineIntegerType as Ty;
    if let ProgramValue::UInt64(term) = cell.value.numeric_value() {
        use crate::kernel::{KernelTerm, MachineBinaryOp as Op, RetainedUInt64};

        let retained_byte = match stored {
            ProgramValue::UInt8(bits) if bits.operand_root().is_shared_machine_operand() => {
                let byte = bits
                    .operand_root()
                    .checking_machine_cast_preserving_sign_pairs(Ty::UInt8, Ty::Int32);
                // The widened byte is nonnegative. Keep the same unsigned
                // extension spelling that the byte-store path has always used.
                let wide = byte.checking_legacy_machine_conversion(Ty::UInt32, Ty::UInt64);
                RetainedUInt64::from_operator_result(wide).ok()
            }
            _ => None,
        };
        let byte = retained_byte.or_else(|| {
            RetainedUInt64::from_operator_result(KernelTerm::machine_cast_folded(
                crate::kernel::MachineCastSpelling::UInt64From32,
                Ty::UInt32,
                Ty::UInt64,
                MachineOperandView::Shared(&byte_word(stored)?),
            ))
            .ok()
        })?;
        let literal = |bits| KernelTerm::machine_word(Ty::UInt64, bits);
        let masked = term
            .clone()
            .operator_binary(Op::BitwiseAnd, literal(u128::from(mask64)))
            .ok()?;
        let shifted = byte
            .operator_binary(Op::ShiftLeft, literal(u128::from(shift)))
            .ok()?;
        return Some(ProgramValue::UInt64(
            masked
                .operator_binary(Op::BitwiseOr, shifted.into_operator_root())
                .ok()?,
        ));
    }

    let byte = byte_word(stored)?;
    let update32 = |term: &KernelTerm| {
        let int32 = Ty::Int32;
        let kept = word_op(
            int32,
            MachineBinaryOp::BitwiseAnd,
            term,
            &literal(int32, mask32),
        );
        place_byte(&kept, &byte, cell.byte)
    };
    Some(match cell.value.numeric_value() {
        // A 16-bit cell is updated in its 32-bit widening and converted back.
        ProgramValue::UInt16(term) => {
            let widened = cast(Ty::UInt16, Ty::UInt32, term.operand_root());
            let updated = cast(Ty::UInt32, Ty::UInt16, &update32(&widened));
            ProgramValue::UInt16(crate::kernel::RetainedUInt16::from_exact_root(&updated)?)
        }
        ProgramValue::Int32(term) => {
            crate::kernel::execution_value::ExecutionValue::Shared(update32(term.operand_root()))
                .into_native()
        }
        ProgramValue::UInt32(term) => {
            ProgramValue::UInt32(uint32_word(&update32(term.operand_root()))?)
        }
        ProgramValue::Int16(term) => {
            let value = MachineOperandView::Shared(term.operand_root())
                .written_literal()?
                .constant_at(Ty::Int16)?
                .bits() as u32;
            let byte = byte_constant(&byte)?;
            let bits = (value & 0xFFFF & mask32) | ((byte & 0xFF) << shift);
            crate::kernel::int16(bits as u16 as i16 as i32 as u32)
        }
        ProgramValue::Int64(term) => {
            let operand = MachineOperandView::Shared(term.operand_root());
            let (value, byte) = (operand.int64_constant()?, byte_constant(&byte)?);
            let bits = (value as u64 & mask64) | (u64::from(byte & 0xFF) << shift);
            ProgramValue::int64_literal(bits as i64)
        }
        _ => return None,
    })
}

/// The bits of a constant 32-bit byte word.
fn byte_constant(byte: &KernelTerm) -> Option<u32> {
    MachineOperandView::Shared(byte)
        .written_literal()?
        .constant_at(MachineIntegerType::Int32)
        .map(|constant| constant.bits() as u32)
}
