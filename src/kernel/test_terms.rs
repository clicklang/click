//! Thin test builders that construct `KernelTerm` producers and the program
//! values holding them directly, with no old machine tree. Each builds the
//! same term the corresponding old smart constructor imported to, for
//! operands the old constructor does not fold.

use crate::kernel::{
    Address, AllocationSize, KernelTerm, KernelType, MachineIntegerType, MemoryRange, ProgramValue,
    RangeIndexKind, RetainedInt32, RetainedUInt64, StoredMachineTerm, Variable,
};

mod offsets;
pub(crate) mod root_condition;
mod values;
mod words;
pub(crate) use offsets::*;
pub(crate) use values::*;
pub(crate) use words::*;

/// A declared machine integer variable at `format`.
pub(crate) fn machine_variable(format: MachineIntegerType, variable: Variable) -> KernelTerm {
    KernelTerm::variable(KernelType::Program(format.program_type()), variable)
}

/// A written literal of `format` with the given bits (two's complement for a
/// signed format).
pub(crate) fn machine_literal(format: MachineIntegerType, bits: u128) -> KernelTerm {
    KernelTerm::written_machine_literal(format, bits)
}

/// The `int32` program value of an `int32` producer.
pub(crate) fn int32_value(root: impl Int32Operand) -> ProgramValue {
    root.into_int32_value()
}

/// The `int32` program value of the literal `bits`.
pub(crate) fn int32_literal_value(bits: u32) -> ProgramValue {
    int32_value(machine_literal(MachineIntegerType::Int32, bits.into()))
}

/// The `int32` program value of the variable `id`.
pub(crate) fn int32_variable_value(id: u64) -> ProgramValue {
    int32_value(machine_variable(MachineIntegerType::Int32, Variable(id)))
}

/// An `int32` literal producer.
pub(crate) fn int32_literal(bits: u32) -> KernelTerm {
    machine_literal(MachineIntegerType::Int32, bits.into())
}

/// An `int32` variable producer.
pub(crate) fn int32_variable(id: u64) -> KernelTerm {
    machine_variable(MachineIntegerType::Int32, Variable(id))
}

/// The stored operand of a machine integer producer, as a kernel API that
/// takes a `StoredMachineTerm` holds it.
pub(crate) fn stored(root: KernelTerm) -> StoredMachineTerm {
    StoredMachineTerm::from_root(root).expect("a machine integer producer")
}

/// The four-byte-element range `base[start..end)` with `int32` bounds, the
/// range `MemoryRange::new` builds.
pub(crate) fn int32_range(base: Address, start: KernelTerm, end: KernelTerm) -> MemoryRange {
    MemoryRange::from_bound_operands(base, stored(start), stored(end), 4, RangeIndexKind::Int32)
}

/// A 32-bit byte count, the size `AllocationSize::int32` builds.
pub(crate) fn int32_allocation_size(bytes: KernelTerm) -> AllocationSize {
    AllocationSize::from_stored(stored(bytes)).expect("an int32 byte count")
}

/// The four-byte-element range `base[start..end)` with literal `int32`
/// bounds.
pub(crate) fn int32_literal_range(base: Address, start: u32, end: u32) -> MemoryRange {
    int32_range(base, int32_literal(start), int32_literal(end))
}

/// A `uint64` program value holding `root`.
pub(crate) fn uint64_value(root: KernelTerm) -> ProgramValue {
    ProgramValue::UInt64(RetainedUInt64::from_exact_root(&root).expect("a uint64 producer"))
}

/// The `uint64` program value of the variable `id`.
pub(crate) fn uint64_variable_value(id: u64) -> ProgramValue {
    uint64_value(machine_variable(MachineIntegerType::UInt64, Variable(id)))
}

/// A `uint64` literal producer.
pub(crate) fn uint64_literal(bits: u64) -> KernelTerm {
    machine_literal(MachineIntegerType::UInt64, bits.into())
}

/// The range `base[start..end)` with `uint64` bounds and `element_width`-byte
/// elements, the range `MemoryRange::new_wide` builds.
pub(crate) fn uint64_range(
    base: Address,
    start: KernelTerm,
    end: KernelTerm,
    element_width: u32,
) -> MemoryRange {
    uint64_stored_range(base, stored(start), stored(end), element_width)
}

/// The range `base[start..end)` with stored `uint64` bounds.
pub(crate) fn uint64_stored_range(
    base: Address,
    start: StoredMachineTerm,
    end: StoredMachineTerm,
    element_width: u32,
) -> MemoryRange {
    MemoryRange::from_bound_operands(base, start, end, element_width, RangeIndexKind::UInt64)
}

/// One `uint64` read of `address` in the entry memory, stored both as its
/// rootless old word and rooted at its typed read descriptor.
pub(crate) fn uint64_entry_read_bound_forms(
    address: &Address,
) -> (StoredMachineTerm, StoredMachineTerm) {
    let point = crate::kernel::ExecutionState::new()
        .begin_function_entry_memory()
        .program_point()
        .for_indexed_cell_read();
    let kind = crate::kernel::LoadKind::Bits64;
    crate::kernel::eval::record_read_access_width(&point, address, kind, 8);
    let read =
        crate::kernel::WrittenMachineRead::named(point.clone(), Box::new(address.clone()), kind);
    let written =
        StoredMachineTerm::from_written_word(MachineIntegerType::UInt64, read.into_word());
    let descriptor =
        KernelTerm::scalar_read_descriptor(MachineIntegerType::UInt64, &point, address, kind)
            .expect("uint64 read descriptor");
    (written, stored(descriptor))
}

/// The `int32` sum `left + right`, retained without folding. Use it only for
/// operands the old smart `add` would not fold: neither a zero, nor two
/// literals, nor a subtraction whose subtrahend is `right`.
pub(crate) fn int32_add(left: KernelTerm, right: KernelTerm) -> KernelTerm {
    KernelTerm::machine_binary_shared(
        MachineIntegerType::Int32,
        crate::kernel::MachineBinaryOp::Add,
        [left, right],
    )
}

/// An `int32` variable producer of `variable`.
pub(crate) fn int32_var(variable: Variable) -> KernelTerm {
    machine_variable(MachineIntegerType::Int32, variable)
}

/// The unfolded `int32` operator node `left op right`. Use it only for
/// operands the old smart constructor would not fold.
pub(crate) fn int32_binary(
    op: crate::kernel::MachineBinaryOp,
    left: KernelTerm,
    right: KernelTerm,
) -> KernelTerm {
    KernelTerm::machine_binary_shared(MachineIntegerType::Int32, op, [left, right])
}

/// The `int32` difference `left - right`, retained without folding.
pub(crate) fn int32_subtract(left: KernelTerm, right: KernelTerm) -> KernelTerm {
    int32_binary(crate::kernel::MachineBinaryOp::Subtract, left, right)
}

/// The `int32` product `left * right`, retained without folding.
pub(crate) fn int32_multiply(left: KernelTerm, right: KernelTerm) -> KernelTerm {
    int32_binary(crate::kernel::MachineBinaryOp::Multiply, left, right)
}

/// The written read of `kind` at `address` named by `point`, carried at
/// `format`: the producer `read_named` retained.
pub(crate) fn machine_read(
    format: MachineIntegerType,
    point: impl Into<crate::kernel::ProgramPoint>,
    address: Address,
    kind: crate::kernel::LoadKind,
) -> KernelTerm {
    let read = crate::kernel::WrittenMachineRead::named(point.into(), Box::new(address), kind);
    StoredMachineTerm::from_written_read(format, read)
        .producer_root()
        .expect("a written read producer")
}

/// The `int32` read of `address` named by `point`.
pub(crate) fn int32_read(
    point: impl Into<crate::kernel::ProgramPoint>,
    address: Address,
) -> KernelTerm {
    machine_read(
        MachineIntegerType::Int32,
        point,
        address,
        crate::kernel::LoadKind::Int32,
    )
}

/// Root-form twins of the `StoredConditionTerm` comparison constructors,
/// formed over the operands' roots by `machine_compare_views`, which applies
/// the same literal and bound folds as the written constructors.
pub(crate) mod conditions {
    use crate::kernel::{
        CompareRelation, KernelTerm, MachineIntegerType, MachineOperandView, StoredConditionTerm,
    };

    /// `left relation right` at `format`, through the view constructor the
    /// written constructor of that width delegates to.
    pub(crate) fn compare(
        format: MachineIntegerType,
        relation: CompareRelation,
        left: &KernelTerm,
        right: &KernelTerm,
    ) -> StoredConditionTerm {
        let operands = [left, right].map(MachineOperandView::Shared);
        match (format, relation) {
            (MachineIntegerType::Int32 | MachineIntegerType::UInt32, _) => {
                StoredConditionTerm::word32_compare_views(format, relation, operands)
            }
            (MachineIntegerType::Int64 | MachineIntegerType::UInt64, CompareRelation::Equal) => {
                StoredConditionTerm::word64_equal_views(operands)
            }
            (MachineIntegerType::UInt64, _) => {
                let [left, right] = operands;
                StoredConditionTerm::unsigned_word64_order_views(relation, left, right)
            }
            (MachineIntegerType::Int64, _) => {
                let [left, right] = operands;
                StoredConditionTerm::signed_word64_order_views(relation, left, right)
            }
            _ => StoredConditionTerm::machine_compare_views(format, relation, operands),
        }
    }

    macro_rules! comparisons {
        ($($name:ident: $format:ident $relation:ident;)*) => {$(
            pub(crate) fn $name(left: KernelTerm, right: KernelTerm) -> StoredConditionTerm {
                compare(
                    MachineIntegerType::$format,
                    CompareRelation::$relation,
                    &left,
                    &right,
                )
            }
        )*};
    }

    comparisons! {
        int32_equal: Int32 Equal;
        signed_less_than: Int32 LessThan;
        signed_less_equal: Int32 LessEqual;
        signed_greater_than: Int32 GreaterThan;
        signed_greater_equal: Int32 GreaterEqual;
        uint32_equal: UInt32 Equal;
        unsigned_less_than: UInt32 LessThan;
        unsigned_less_equal: UInt32 LessEqual;
        unsigned_greater_than: UInt32 GreaterThan;
        unsigned_greater_equal: UInt32 GreaterEqual;
        uint64_equal: UInt64 Equal;
        uint64_less_than: UInt64 LessThan;
        uint64_less_equal: UInt64 LessEqual;
        uint64_greater_than: UInt64 GreaterThan;
        uint64_greater_equal: UInt64 GreaterEqual;
        int64_equal: Int64 Equal;
        int64_less_than: Int64 LessThan;
        int64_less_equal: Int64 LessEqual;
        int64_greater_than: Int64 GreaterThan;
        int64_greater_equal: Int64 GreaterEqual;
    }

    /// Whether `left op right` overflows at `format`, folding two literals as
    /// `machine_overflows` does.
    pub(crate) fn overflows(
        format: MachineIntegerType,
        op: crate::kernel::OverflowOperation,
        left: &KernelTerm,
        right: &KernelTerm,
    ) -> StoredConditionTerm {
        let [left, right] = [left, right].map(MachineOperandView::Shared);
        if let [Some(a), Some(b)] = [left, right].map(MachineOperandView::written_literal)
            && let Some(value) = a.overflows(format, op, &b)
        {
            return StoredConditionTerm::constant(value);
        }
        StoredConditionTerm::machine_overflows_views(format, op, [left, right])
    }

    macro_rules! overflows {
        ($($name:ident: $op:ident;)*) => {$(
            pub(crate) fn $name(left: KernelTerm, right: KernelTerm) -> StoredConditionTerm {
                overflows(
                    MachineIntegerType::Int32,
                    crate::kernel::OverflowOperation::$op,
                    &left,
                    &right,
                )
            }
        )*};
    }

    overflows! {
        signed_add_overflows: Add;
        signed_subtract_overflows: Subtract;
        signed_multiply_overflows: Multiply;
        signed_divide_overflows: Divide;
        signed_shift_left_overflows: ShiftLeft;
    }
}

/// The operand view of a root, for kernel queries over operand views.
pub(crate) fn view(root: &KernelTerm) -> crate::kernel::MachineOperandView<'_> {
    crate::kernel::MachineOperandView::Shared(root)
}

/// `address` advanced by `elements` elements of `byte_width` bytes, with an
/// `int32` index: the address `offset_by_elements` builds.
pub(crate) fn offset_by_int32_elements(
    address: &Address,
    elements: KernelTerm,
    byte_width: u32,
) -> Address {
    address.offset_by_shared_elements(int32_index(elements), byte_width)
}

/// The retained `int32` index operand of `root`.
pub(crate) fn int32_index(root: KernelTerm) -> crate::kernel::SharedMachineIntegerTerm {
    crate::kernel::SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, root)
        .expect("an int32 index producer")
}

/// The scaled `int32` index `value * byte_width` as an address offset, with a
/// literal index folded to its displacement as `scale_int32` folds it.
pub(crate) fn scale_int32(value: KernelTerm, byte_width: i64) -> crate::kernel::AddressOffset {
    use crate::kernel::OffsetTree;
    let index = int32_index(value);
    match index.operand_view().word32_constant() {
        Some(value) => crate::kernel::AddressOffset::constant(i64::from(value as i32) * byte_width),
        None => crate::kernel::AddressOffset::int32_scaled(index, byte_width),
    }
}

/// The compatibility word of a root, for the remaining kernel APIs that
/// accept only `OldMachineTerm`. Each call site marks one such dependency;
/// delete it when the API takes the root.
pub(crate) fn old_word(root: &KernelTerm) -> crate::kernel::OldMachineTerm {
    stored(root.clone()).old_form().clone()
}

fn int32_literal_bits(root: &KernelTerm) -> Option<u32> {
    crate::kernel::MachineOperandView::Shared(root).word32_constant()
}

/// `left + right` at `int32` with the literal folds of the old smart `add`:
/// two literals add, and a zero operand leaves the other.
pub(crate) fn int32_sum(left: KernelTerm, right: KernelTerm) -> KernelTerm {
    match (int32_literal_bits(&left), int32_literal_bits(&right)) {
        (Some(a), Some(b)) => int32_literal(a.wrapping_add(b)),
        (_, Some(0)) => left,
        (Some(0), _) => right,
        _ => int32_add(left, right),
    }
}

/// `left - right` at `int32` with the literal folds of the old smart
/// `subtract`: two literals subtract, `x - 0` is `x`, and `x - x` is zero.
pub(crate) fn int32_difference(left: KernelTerm, right: KernelTerm) -> KernelTerm {
    match (int32_literal_bits(&left), int32_literal_bits(&right)) {
        (Some(a), Some(b)) => int32_literal(a.wrapping_sub(b)),
        (_, Some(0)) => left,
        _ if left == right => int32_literal(0),
        _ => int32_subtract(left, right),
    }
}

/// `left * right` at `int32` with the literal folds of the old smart
/// `multiply`: two literals multiply, a one leaves the other, a zero is zero.
pub(crate) fn int32_product(left: KernelTerm, right: KernelTerm) -> KernelTerm {
    match (int32_literal_bits(&left), int32_literal_bits(&right)) {
        (Some(a), Some(b)) => int32_literal(a.wrapping_mul(b)),
        (_, Some(1)) => left,
        (Some(1), _) => right,
        (_, Some(0)) | (Some(0), _) => int32_literal(0),
        _ => int32_multiply(left, right),
    }
}

/// Root-form element offsets of an address.
pub(crate) trait RootElementOffsets {
    /// This address advanced by `elements` four-byte elements with an
    /// `int32` index: the address `offset_by_int32_elements` builds.
    fn offset_by_int32_root(&self, elements: KernelTerm) -> Address;

    /// This address advanced by `elements` elements of `byte_width` bytes
    /// with an `int32` index: the address `offset_by_elements` builds.
    fn offset_by_root_elements(&self, elements: KernelTerm, byte_width: u32) -> Address;
}

impl RootElementOffsets for Address {
    fn offset_by_int32_root(&self, elements: KernelTerm) -> Address {
        offset_by_int32_elements(self, elements, 4)
    }

    fn offset_by_root_elements(&self, elements: KernelTerm, byte_width: u32) -> Address {
        offset_by_int32_elements(self, elements, byte_width)
    }
}

/// The machine cast of `operand` from `source` to `destination`, as written.
pub(crate) fn machine_cast(
    source: MachineIntegerType,
    destination: MachineIntegerType,
    operand: KernelTerm,
) -> KernelTerm {
    KernelTerm::machine_cast_shared(
        crate::kernel::MachineCastSpelling::Generic,
        source,
        destination,
        operand,
    )
}

/// The `int32` fold over `start..end` from `initial` with `body`, simplified
/// as `KernelFold::checked_machine_word` simplifies it.
pub(crate) fn int32_fold(
    start: KernelTerm,
    end: KernelTerm,
    initial: KernelTerm,
    accumulator: Variable,
    item: Variable,
    body: KernelTerm,
) -> KernelTerm {
    let fold = crate::kernel::KernelFold::new(
        crate::kernel::KernelFoldIndex::Int32,
        accumulator,
        item,
        [start, end, initial, body],
    )
    .expect("int32 fold parts");
    fold.simplify_machine().unwrap_or_else(|| fold.into_term())
}

/// The unfolded operator node `left op right` at `format`.
pub(crate) fn machine_binary(
    format: MachineIntegerType,
    op: crate::kernel::MachineBinaryOp,
    left: KernelTerm,
    right: KernelTerm,
) -> KernelTerm {
    KernelTerm::machine_binary_shared(format, op, [left, right])
}

/// A `uint64` variable producer of `variable`.
pub(crate) fn uint64_var(variable: Variable) -> KernelTerm {
    machine_variable(MachineIntegerType::UInt64, variable)
}

/// The stored operand of `root` observed at `format`.
pub(crate) fn stored_at(format: MachineIntegerType, root: KernelTerm) -> StoredMachineTerm {
    stored(root.with_machine_observation_type(format))
}

/// The machine cast of `operand` from `source` to `destination` with the
/// written cast `spelling`.
pub(crate) fn machine_cast_spelled(
    spelling: crate::kernel::MachineCastSpelling,
    source: MachineIntegerType,
    destination: MachineIntegerType,
    operand: KernelTerm,
) -> KernelTerm {
    KernelTerm::machine_cast_shared(spelling, source, destination, operand)
}

/// An `int64` literal producer.
pub(crate) fn int64_literal(value: i64) -> KernelTerm {
    machine_literal(MachineIntegerType::Int64, value as u64 as u128)
}

/// A `uint32` literal producer.
pub(crate) fn uint32_literal(bits: u32) -> KernelTerm {
    machine_literal(MachineIntegerType::UInt32, bits.into())
}

/// The range `base[start..end)` with `int32` bounds and `element_width`-byte
/// elements, the range `MemoryRange::new_with_element_width` builds.
pub(crate) fn int32_width_range(
    base: Address,
    start: KernelTerm,
    end: KernelTerm,
    element_width: u32,
) -> MemoryRange {
    MemoryRange::from_bound_operands(
        base,
        stored_at(MachineIntegerType::Int32, start),
        stored_at(MachineIntegerType::Int32, end),
        element_width,
        RangeIndexKind::Int32,
    )
}

/// A 32-bit operand a test writes either as a literal or as a root.
pub(crate) trait Int32Operand: Sized {
    fn into_int32_root(self) -> KernelTerm;

    /// The `int32` program value of this operand.
    fn into_int32_value(self) -> ProgramValue {
        let root = self.into_int32_root();
        ProgramValue::Int32(RetainedInt32::from_exact_root(&root).expect("an int32 producer"))
    }
}

impl Int32Operand for u32 {
    fn into_int32_root(self) -> KernelTerm {
        int32_literal(self)
    }
}

impl Int32Operand for KernelTerm {
    fn into_int32_root(self) -> KernelTerm {
        self
    }
}

impl Int32Operand for &KernelTerm {
    fn into_int32_root(self) -> KernelTerm {
        self.clone()
    }
}

impl Int32Operand for crate::kernel::OldMachineTerm {
    fn into_int32_value(self) -> ProgramValue {
        ProgramValue::Int32(RetainedInt32::from_written_word(self))
    }

    fn into_int32_root(self) -> KernelTerm {
        KernelTerm::retained_machine_operand(
            MachineIntegerType::Int32,
            crate::kernel::MachineOperandView::Old(&self),
        )
    }
}

/// The written `int32` index node `value * byte_width`, unfolded: the offset
/// `AddressOffset::scaled_int32_node` builds.
pub(crate) fn scaled_int32_node(
    value: KernelTerm,
    byte_width: i64,
) -> crate::kernel::AddressOffset {
    use crate::kernel::OffsetTree;
    crate::kernel::AddressOffset::int32_scaled(int32_index(value), byte_width)
}

/// The written `int64` index node `value * byte_width`, unfolded: the offset
/// `AddressOffset::scaled_int64_node` builds.
pub(crate) fn scaled_int64_node(
    value: KernelTerm,
    byte_width: i64,
    unsigned: bool,
) -> crate::kernel::AddressOffset {
    use crate::kernel::OffsetTree;
    let index = view(&value).retain(MachineIntegerType::Int64);
    crate::kernel::AddressOffset::int64_scaled(index, byte_width, unsigned)
}

/// The unsimplified `int32` fold node over `start..end`: the fold a written
/// `RangeFold` term denotes.
pub(crate) fn int32_fold_node(
    start: KernelTerm,
    end: KernelTerm,
    initial: KernelTerm,
    accumulator: Variable,
    item: Variable,
    body: KernelTerm,
) -> KernelTerm {
    crate::kernel::KernelFold::new(
        crate::kernel::KernelFoldIndex::Int32,
        accumulator,
        item,
        [start, end, initial, body],
    )
    .expect("int32 fold parts")
    .into_term()
}

/// The `int32` choice `condition ? then_value : else_value`, as written.
pub(crate) fn int32_if(
    condition: &crate::kernel::StoredConditionTerm,
    then_value: KernelTerm,
    else_value: KernelTerm,
) -> KernelTerm {
    let guard = condition.root().cloned().expect("a rooted condition");
    KernelTerm::machine_if_shared(MachineIntegerType::Int32, [guard, then_value, else_value])
}

/// The `uint64` word of a pointer: the term `integer_address` builds.
pub(crate) fn integer_address(address: &Address) -> KernelTerm {
    KernelTerm::integer_pointer_word(address)
}

/// The `uint64` observation of `address` with `object_class`, as written.
pub(crate) fn numeric_address(
    address: &Address,
    object_class: crate::kernel::AddressObjectClass,
) -> KernelTerm {
    KernelTerm::numeric_address_term(MachineIntegerType::UInt64, address, object_class)
}

/// The `int32` program value of the read of `address` named by `point`.
pub(crate) fn int32_read_value(
    point: impl Into<crate::kernel::ProgramPoint>,
    address: Address,
) -> ProgramValue {
    let read = crate::kernel::WrittenMachineRead::named(
        point.into(),
        Box::new(address),
        crate::kernel::LoadKind::Int32,
    );
    ProgramValue::Int32(RetainedInt32::from_read(read).expect("an int32 read"))
}

/// `left op right` at `format` with the literal folds of the old smart
/// arithmetic constructors: two literals evaluate (division by zero stays
/// written), `x + 0`, `0 + x`, `x - 0`, `x * 1` and `1 * x` are `x`, and a
/// zero factor is zero. Other operands keep the written node.
pub(crate) fn machine_arithmetic(
    format: MachineIntegerType,
    op: crate::kernel::MachineBinaryOp,
    left: KernelTerm,
    right: KernelTerm,
) -> KernelTerm {
    use crate::kernel::MachineBinaryOp as Op;
    let bits = format.format().bits() as u32;
    let mask = if bits == 128 {
        u128::MAX
    } else {
        (1u128 << bits) - 1
    };
    let signed = format.format().is_signed();
    let literal = |root: &KernelTerm| {
        let (_, value) = view(root).written_literal_bits()?;
        Some(value & mask)
    };
    let extend = |value: u128| -> i128 {
        if signed && bits < 128 && value >> (bits - 1) & 1 == 1 {
            (value | !mask) as i128
        } else {
            value as i128
        }
    };
    let (a, b) = (literal(&left), literal(&right));
    if let (Some(a), Some(b)) = (a, b) {
        let value = match op {
            Op::Add => Some(a.wrapping_add(b)),
            Op::Subtract => Some(a.wrapping_sub(b)),
            Op::Multiply => Some(a.wrapping_mul(b)),
            Op::BitwiseAnd => Some(a & b),
            Op::BitwiseOr => Some(a | b),
            Op::BitwiseXor => Some(a ^ b),
            Op::Divide if b != 0 => Some(if signed {
                extend(a).wrapping_div(extend(b)) as u128
            } else {
                a / b
            }),
            Op::Remainder if b != 0 => Some(if signed {
                extend(a).wrapping_rem(extend(b)) as u128
            } else {
                a % b
            }),
            _ => None,
        };
        if let Some(value) = value {
            return machine_literal(format, value & mask);
        }
    }
    match (op, a, b) {
        (Op::Add | Op::Subtract | Op::BitwiseOr | Op::BitwiseXor, _, Some(0)) => left,
        (Op::Add | Op::BitwiseOr | Op::BitwiseXor, Some(0), _) => right,
        (Op::Multiply, _, Some(1)) => left,
        (Op::Multiply, Some(1), _) => right,
        (Op::Multiply | Op::BitwiseAnd, _, Some(0))
        | (Op::Multiply | Op::BitwiseAnd, Some(0), _) => machine_literal(format, 0),
        _ => machine_binary(format, op, left, right),
    }
}

/// The legacy conversion of `value` from `source` to `destination`: the
/// term the old smart conversion constructors build.
pub(crate) fn convert(
    source: MachineIntegerType,
    destination: MachineIntegerType,
    value: KernelTerm,
) -> KernelTerm {
    value.checking_legacy_machine_conversion(source, destination)
}

/// The range `base[start..end)` with `uint64` bounds and `element_width`-byte
/// elements, the range `MemoryRange::new_wide` builds.
pub(crate) fn wide_range(
    base: Address,
    start: KernelTerm,
    end: KernelTerm,
    element_width: u32,
) -> MemoryRange {
    uint64_stored_range(
        base,
        stored_at(MachineIntegerType::UInt64, start),
        stored_at(MachineIntegerType::UInt64, end),
        element_width,
    )
}

/// Test construction of retained wide words from roots.
pub(crate) trait FromTestRoot: Sized {
    fn from_test_root(root: KernelTerm) -> Self;
}

impl<const SIGNED: bool> FromTestRoot for crate::kernel::RetainedWord64<SIGNED> {
    fn from_test_root(root: KernelTerm) -> Self {
        let format = if SIGNED {
            MachineIntegerType::Int64
        } else {
            MachineIntegerType::UInt64
        };
        Self::from_exact_root(&root.with_machine_observation_type(format))
            .expect("a retained wide producer")
    }
}

/// The `int32` root of an operand view, as a kernel query over roots reads it.
pub(crate) fn int32_operand_root(operand: crate::kernel::MachineOperandView<'_>) -> KernelTerm {
    KernelTerm::retained_machine_operand(MachineIntegerType::Int32, operand)
}

/// The root at `format` of a compatibility word a remaining kernel API or
/// fixture still produces. Each call site marks one such dependency.
pub(crate) fn old_root(
    format: MachineIntegerType,
    word: &crate::kernel::OldMachineTerm,
) -> KernelTerm {
    KernelTerm::retained_machine_operand(format, crate::kernel::MachineOperandView::Old(word))
}
