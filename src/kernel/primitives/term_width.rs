//! The carrier width of a machine-integer term.
//!
//! Recursive checks read the written formats of typed operands. A surrounding
//! observation can change a root's type without changing its literal, load
//! kind or operator. Native narrow values keep their own width, while promoted
//! operations use the carrier selected by the promotion.
//!
//! `root_width` remains a shallow query for written inputs. It never checks
//! the children or collects variable widths.

use super::*;
use crate::kernel::{CompareRelation, MachineBinaryOp, MachineOperandView, OverflowOperation};
use crate::kernel::{FloatOperandView, KernelFloatType, MachineCastSpelling, cast_term};

/// The width of the carrier a term's value occupies.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(crate) enum CarrierWidth {
    /// An 8-bit value of its own: an `int8` or `uint8` value, read, constant
    /// or operator.
    Bits8,
    /// A 16-bit value of its own, a native narrow node.
    Bits16,
    Bits32,
    Bits64,
    Bits128,
}

impl CarrierWidth {
    fn of_bits(bits: u32) -> Self {
        match bits {
            0..=8 => Self::Bits8,
            9..=16 => Self::Bits16,
            17..=32 => Self::Bits32,
            33..=64 => Self::Bits64,
            _ => Self::Bits128,
        }
    }

    pub(crate) fn of_machine_type(integer_type: MachineIntegerType) -> Self {
        Self::of_bits(integer_type.format().bits())
    }

    /// The width of a node of `format`: [`Self::of_machine_type`].
    pub(crate) fn native(format: MachineIntegerType) -> Self {
        Self::of_machine_type(format)
    }

    pub(in crate::kernel) fn of_load(kind: LoadKind) -> Self {
        match kind {
            LoadKind::Int8 | LoadKind::UInt8 => Self::Bits8,
            LoadKind::Int16 | LoadKind::UInt16 => Self::Bits16,
            LoadKind::Int32 | LoadKind::UInt32 | LoadKind::Float32 => Self::Bits32,
            LoadKind::Bits64
            | LoadKind::Algebraic(_)
            | LoadKind::Float64
            | LoadKind::SliceCount => Self::Bits64,
            LoadKind::Int128 | LoadKind::UInt128 => Self::Bits128,
        }
    }

    /// The carrier a value of this tag occupies, or `None` for a value that
    /// is not a machine scalar.
    pub(crate) fn of_value(value: &ProgramValue) -> Option<Self> {
        Some(match value.numeric_value() {
            ProgramValue::PointerInteger(_) => unreachable!("numeric projection"),
            // A `Bool` travels as its 8-bit cast `b as uint8` (rule C1).
            ProgramValue::Bool(_) | ProgramValue::Int8(_) | ProgramValue::UInt8(_) => Self::Bits8,
            ProgramValue::Int16(_) | ProgramValue::UInt16(_) => Self::Bits16,
            ProgramValue::Int32(_) | ProgramValue::UInt32(_) | ProgramValue::Float32(_) => {
                Self::Bits32
            }
            ProgramValue::Int64(_) | ProgramValue::UInt64(_) | ProgramValue::Float64(_) => {
                Self::Bits64
            }
            ProgramValue::Int128(_) | ProgramValue::UInt128(_) => Self::Bits128,
            ProgramValue::Void | ProgramValue::Pointer(_) | ProgramValue::Parameter(_) => {
                return None;
            }
        })
    }
}

/// A place where a term's implied widths disagree.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct WidthMismatch {
    /// The node whose operand or context disagrees, e.g. `64-bit operator`.
    pub(crate) site: &'static str,
    pub(crate) expected: CarrierWidth,
    pub(crate) found: CarrierWidth,
}

impl std::fmt::Display for WidthMismatch {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{}: expected a {:?} carrier, found {:?}",
            self.site, self.expected, self.found
        )
    }
}

type WidthResult = Result<Option<CarrierWidth>, WidthMismatch>;

#[cfg(test)]
thread_local! {
    /// The nodes [`term_width`] and [`root_width`] have read on this thread,
    /// so a scaling test can bound the width reads of a hot path.
    pub(crate) static WIDTH_NODE_READS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Counts one node read by a width reader (tests only).
fn note_width_read() {
    #[cfg(test)]
    WIDTH_NODE_READS.with(|reads| reads.set(reads.get() + 1));
}

thread_local! {
    /// While `condition_variable_widths` runs, the width each variable meets
    /// at a typed position. Empty otherwise.
    static COLLECTED: std::cell::RefCell<Option<Vec<(Variable, CarrierWidth)>>> =
        const { std::cell::RefCell::new(None) };
}

/// Records that `variable` sits where a `width` carrier is expected.
fn note_variable(variable: Variable, width: CarrierWidth) -> Result<(), WidthMismatch> {
    COLLECTED.with(|collected| {
        if let Some(collected) = collected.borrow_mut().as_mut() {
            collected.push((variable, width));
        }
    });
    Ok(())
}

/// The width each variable of a condition is used at, or the first place
/// the condition's widths disagree. A variable used at two widths within the
/// one condition is such a place.
pub(crate) fn condition_variable_widths(
    condition: &StoredConditionTerm,
) -> Result<Vec<(Variable, CarrierWidth)>, WidthMismatch> {
    collect_condition_variable_widths(|| stored_condition_width_mismatch(condition))
}

pub(crate) fn overflow_variable_widths(
    format: MachineIntegerType,
    operation: OverflowOperation,
    operands: [MachineOperandView<'_>; 2],
) -> Result<Vec<(Variable, CarrierWidth)>, WidthMismatch> {
    collect_condition_variable_widths(|| overflow_width_mismatch(format, operation, operands))
}

fn collect_condition_variable_widths(
    mismatch: impl FnOnce() -> Option<WidthMismatch>,
) -> Result<Vec<(Variable, CarrierWidth)>, WidthMismatch> {
    let previous = COLLECTED.with(|collected| collected.replace(Some(Vec::new())));
    let mismatch = mismatch();
    let mut widths = COLLECTED
        .with(|collected| collected.replace(previous))
        .unwrap_or_default();
    if let Some(mismatch) = mismatch {
        return Err(mismatch);
    }
    widths.sort_unstable();
    widths.dedup();
    for pair in widths.windows(2) {
        if pair[0].0 == pair[1].0 {
            return Err(variable_conflict(pair[0].1, pair[1].1));
        }
    }
    Ok(widths)
}

/// A variable used at `found` where it was used at `first` before.
pub(crate) fn variable_conflict(first: CarrierWidth, found: CarrierWidth) -> WidthMismatch {
    WidthMismatch {
        site: "a variable used at another width than before",
        expected: first,
        found,
    }
}

fn expect_operand(
    site: &'static str,
    expected: CarrierWidth,
    operand: MachineOperandView<'_>,
) -> Result<(), WidthMismatch> {
    if let Some(variable) = operand.variable() {
        return note_variable(*variable, expected);
    }
    match term_width(operand)? {
        Some(found) if found != expected => Err(WidthMismatch {
            site,
            expected,
            found,
        }),
        _ => Ok(()),
    }
}

fn cast_width(
    spelling: MachineCastSpelling,
    source: MachineIntegerType,
    destination: MachineIntegerType,
    operand: MachineOperandView<'_>,
) -> WidthResult {
    use CarrierWidth::{Bits32, Bits64};
    use MachineCastSpelling::*;
    let (site, input, output) = match spelling {
        Generic => (
            "MachineIntegerCast operand",
            CarrierWidth::of_machine_type(source),
            CarrierWidth::of_machine_type(destination),
        ),
        Int64From32 | UInt64From32 | Int64FromUInt32 | UInt64FromInt32 => {
            ("32-to-64-bit conversion", Bits32, Bits64)
        }
        UInt32From64 => ("64-to-32-bit conversion", Bits64, Bits32),
        UInt64FromInt64 => ("64-bit conversion", Bits64, Bits64),
    };
    expect_operand(site, input, operand)?;
    Ok(Some(output))
}

fn choice_width(
    condition: BooleanOperandView<'_>,
    [yes, no]: [MachineOperandView<'_>; 2],
) -> WidthResult {
    condition_width_mismatch(condition).map_or(Ok(()), Err)?;
    let width = unify("If arms", term_width(yes)?, term_width(no)?)?;
    if let Some(width) = width {
        for arm in [yes, no] {
            if let Some(variable) = arm.variable() {
                note_variable(*variable, width)?;
            }
        }
    }
    Ok(width)
}

fn fold_width([start, end, initial, body]: [MachineOperandView<'_>; 4]) -> WidthResult {
    unify("RangeFold bounds", term_width(start)?, term_width(end)?)?;
    unify("RangeFold value", term_width(initial)?, term_width(body)?)
}

/// The non-32-bit operator formats are the 64-bit formats
/// and the 8- and 16-bit formats' native sign-free operators
/// (`+ - * & | ^ <<` and `~`, [`is_native_narrow_operator`]). A node at any
/// other format, or a narrow node of another operator, is malformed, and is
/// reported as a 64-bit operator meeting the format's width.
fn machine_operator_width(
    site: &'static str,
    format: MachineIntegerType,
    narrow_operator: bool,
) -> Result<CarrierWidth, WidthMismatch> {
    match format {
        MachineIntegerType::Int64 | MachineIntegerType::UInt64 => Ok(CarrierWidth::Bits64),
        MachineIntegerType::Int8
        | MachineIntegerType::UInt8
        | MachineIntegerType::Int16
        | MachineIntegerType::UInt16
            if narrow_operator =>
        {
            Ok(CarrierWidth::native(format))
        }
        _ => Err(WidthMismatch {
            site,
            expected: CarrierWidth::Bits64,
            found: CarrierWidth::native(format),
        }),
    }
}

/// Whether an 8- or 16-bit format has a native node for `op`: the sign-free
/// operators `+ - * & | ^ <<` (decision G4). Division, remainder and right
/// shifts read a sign and stay promoted for now.
pub(crate) fn is_native_narrow_operator(op: MachineBinaryOp) -> bool {
    matches!(
        op,
        MachineBinaryOp::Add
            | MachineBinaryOp::Subtract
            | MachineBinaryOp::Multiply
            | MachineBinaryOp::BitwiseAnd
            | MachineBinaryOp::BitwiseOr
            | MachineBinaryOp::BitwiseXor
            | MachineBinaryOp::ShiftLeft
    )
}

/// Unifies two widths that must agree, such as the arms of an `If`.
fn unify(
    site: &'static str,
    left: Option<CarrierWidth>,
    right: Option<CarrierWidth>,
) -> WidthResult {
    match (left, right) {
        (Some(left), Some(right)) if left != right => Err(WidthMismatch {
            site,
            expected: left,
            found: right,
        }),
        (Some(width), _) | (_, Some(width)) => Ok(Some(width)),
        (None, None) => Ok(None),
    }
}

/// Compatibility inputs still occur under written and imported scalar roots.
fn written_width(term: &OldMachineTerm) -> WidthResult {
    use OldMachineTerm as T;
    note_width_read();
    use CarrierWidth::Bits64;
    match term {
        // A slice application's count is a `usize`.
        T::SharedLeaf(_) | T::PureApplicationCount(_) => Ok(Some(Bits64)),
        T::RetainedLiteral(leaf) => Ok(Some(CarrierWidth::of_machine_type(leaf.literal_bits().0))),

        T::RetainedVariable(_) | T::IntegerAddress(_, _) => Ok(None),
        T::RetainedBinary { .. } | T::RetainedUnary(_) => {
            operator_width(MachineOperandView::Old(term))
        }
        T::If {
            condition,
            then_term,
            else_term,
        } => choice_width(
            condition.producer_view(),
            [then_term.as_ref(), else_term.as_ref()].map(MachineOperandView::Old),
        ),
        T::RangeFold {
            start,
            end,
            initial,
            body,
            ..
        } => fold_width(
            [
                start.as_ref(),
                end.as_ref(),
                initial.as_ref(),
                body.as_ref(),
            ]
            .map(MachineOperandView::Old),
        ),
        T::PureFunctionApplication { arguments, .. } => {
            for argument in arguments {
                written_width(argument)?;
            }
            Ok(None)
        }
        T::ClickFunctionApplication { .. } | T::AlgebraicMatch { .. } => Ok(None),
        T::MemoryLoad(_, _, kind) => Ok(Some(CarrierWidth::of_load(*kind))),
        T::IntegerToMachine { destination, .. } => {
            Ok(Some(CarrierWidth::of_machine_type(*destination)))
        }
        // Rule C1: the cast's carrier is its format's; its operand is a
        // condition, whose own widths are checked.
        T::BoolCast { to, value } => {
            stored_condition_width_mismatch(value).map_or(Ok(()), Err)?;
            Ok(Some(CarrierWidth::of_machine_type(*to)))
        }
        T::Cast {
            spelling,
            value,
            from,
            to,
        } => cast_width(*spelling, *from, *to, MachineOperandView::Old(value)),
        T::FloatArithmetic(operation) => {
            float_operation_width(operation.format(), operation.operands())
        }
    }
}

/// The carrier width a term's root node fixes, read from that node alone:
/// a constant by its shape, an operator or cast by its format or
/// destination, a load by its kind. `None` where the root does not fix it (a
/// variable, an application, an `If` or a fold, whose width lives in their
/// operands). O(1): unlike [`term_width`], it checks no operand, so a hot
/// path may call it once per interned node.
pub(crate) fn root_width(term: &OldMachineTerm) -> Option<CarrierWidth> {
    use OldMachineTerm as T;
    note_width_read();
    use CarrierWidth::{Bits32, Bits64};
    Some(match term {
        T::SharedLeaf(_) | T::PureApplicationCount(_) => Bits64,
        T::RetainedLiteral(leaf) => CarrierWidth::of_machine_type(leaf.literal_bits().0),

        T::RetainedVariable(_)
        | T::IntegerAddress(_, _)
        | T::If { .. }
        | T::RangeFold { .. }
        | T::PureFunctionApplication { .. }
        | T::ClickFunctionApplication { .. }
        | T::AlgebraicMatch { .. } => return None,
        crate::kernel::binary_bitvector32_term!(_l, _r) => Bits32,
        crate::kernel::OldMachineTerm::RetainedUnary(unary)
            if unary.parts().0.format().bits() == 32 =>
        {
            Bits32
        }
        T::MemoryLoad(_, _, kind) => CarrierWidth::of_load(*kind),
        T::IntegerToMachine { destination, .. } => CarrierWidth::of_machine_type(*destination),
        T::BoolCast { to, .. } => CarrierWidth::of_machine_type(*to),
        T::Cast {
            spelling: MachineCastSpelling::Generic,
            to: destination,
            ..
        } => CarrierWidth::of_machine_type(*destination),
        cast_term!(Int64From32, _)
        | cast_term!(UInt64From32, _)
        | cast_term!(Int64FromUInt32, _)
        | cast_term!(UInt64FromInt32, _)
        | cast_term!(UInt64FromInt64, _) => Bits64,
        cast_term!(UInt32From64, _) => Bits32,
        T::RetainedBinary { format, .. } => CarrierWidth::native(*format),
        T::RetainedUnary(unary) => CarrierWidth::native(unary.parts().0),
        T::FloatArithmetic(operation) => match operation.format() {
            crate::kernel::KernelFloatType::Float32 => Bits32,
            crate::kernel::KernelFloatType::Float64 => Bits64,
        },
    })
}

/// Where a `ProgramValue`'s term disagrees with its tag or with itself.
pub(crate) fn value_width_mismatch(value: &ProgramValue) -> Option<WidthMismatch> {
    let expected = CarrierWidth::of_value(value)?;
    if let ProgramValue::Bool(byte) = value.numeric_value() {
        return expect_operand(value_site(value), expected, byte.operand_view()).err();
    }
    if let Some(FloatOperandView::Shared(root)) = FloatOperandView::from_value(value) {
        return expect_operand(
            value_site(value),
            expected,
            MachineOperandView::Shared(root),
        )
        .err();
    }
    // A successful retained check is sufficient for ordinary validation.
    // For diagnostics and variable collection, check the selected operands below.
    if !COLLECTED.with(|collected| collected.borrow().is_some())
        && let Some((_, MachineOperandView::Shared(root))) =
            value.numeric_value().written_integer_operand()
        && matches!(retained_word64_width_mismatch(root), Some(None))
    {
        return None;
    }
    let operand = crate::kernel::spec::program_value_bitvector_input(value.numeric_value())?;
    expect_operand(value_site(value), expected, operand).err()
}

/// Check retained arithmetic without naming any read. The outer option
/// indicates whether the borrowed walk handled every operand.
pub(in crate::kernel) fn retained_word64_width_mismatch(
    root: &KernelTerm,
) -> Option<Option<WidthMismatch>> {
    use CarrierWidth::{Bits8, Bits16, Bits32, Bits64};
    let (expected, site) = match root.ty() {
        KernelType::Program(ProgramType::Int8) => (Bits8, "ProgramValue::Int8"),
        KernelType::Program(ProgramType::UInt8) => (Bits8, "ProgramValue::UInt8"),
        KernelType::Program(ProgramType::Int16) => (Bits16, "ProgramValue::Int16"),
        KernelType::Program(ProgramType::UInt16) => (Bits16, "ProgramValue::UInt16"),
        KernelType::Program(ProgramType::Int32) => (Bits32, "ProgramValue::Int32"),
        KernelType::Program(ProgramType::UInt32) => (Bits32, "ProgramValue::UInt32"),
        KernelType::Program(ProgramType::Int64) => (Bits64, "ProgramValue::Int64"),
        KernelType::Program(ProgramType::UInt64) => (Bits64, "ProgramValue::UInt64"),
        _ => return None,
    };
    let mut pending = vec![(root, expected, site)];
    let mut visited = std::collections::HashSet::new();
    while let Some((node, expected, site)) = pending.pop() {
        let node = node.retained_observation_producer();
        if !visited.insert((node.id(), expected)) {
            continue;
        }
        note_width_read();
        let found = match node.node() {
            KernelTermNode::MachineBinary {
                format,
                operator,
                arguments: [left, right],
            } if !matches!(
                operator,
                MachineBinaryOp::ShiftLeft | MachineBinaryOp::ShiftRight
            ) =>
            {
                let width = if format.format().bits() == 32 {
                    Bits32
                } else {
                    match machine_operator_width(
                        "format-carrying binary operator",
                        *format,
                        is_native_narrow_operator(*operator),
                    ) {
                        Ok(width) => width,
                        Err(mismatch) => return Some(Some(mismatch)),
                    }
                };
                let operand_site = match width {
                    Bits32 => "32-bit operator",
                    Bits64 => "64-bit operator",
                    _ => "narrow operator",
                };
                pending.extend([(right, width, operand_site), (left, width, operand_site)]);
                width
            }
            KernelTermNode::MachineCast {
                encoding,
                source,
                destination,
                operand,
            } => {
                let operand_site = match encoding {
                    MachineCastSpelling::Generic => "MachineIntegerCast operand",
                    MachineCastSpelling::UInt32From64 => "64-to-32-bit conversion",
                    MachineCastSpelling::UInt64FromInt64 => "64-bit conversion",
                    _ => "32-to-64-bit conversion",
                };
                pending.push((
                    operand,
                    CarrierWidth::of_machine_type(*source),
                    operand_site,
                ));
                CarrierWidth::of_machine_type(*destination)
            }
            KernelTermNode::MemoryLoad { kind, .. } => CarrierWidth::of_load(*kind),
            kind => match kind.written_word_slot() {
                Some(WrittenWordSlot::Compound(compound)) => {
                    if let Some(mismatch) =
                        written_cast_width_mismatch(compound.parts(), expected, site)?
                    {
                        return Some(Some(mismatch));
                    }
                    continue;
                }
                Some(WrittenWordSlot::Read(read, _)) => {
                    CarrierWidth::of_load(read.written_read_parts().2)
                }
                _ => match MachineOperandView::Shared(node).written_leaf()? {
                    WrittenMachineLeaf::Literal(format, _) => CarrierWidth::of_machine_type(format),
                    WrittenMachineLeaf::ThreadHandle(_) => Bits64,
                    WrittenMachineLeaf::Variable(_) => continue,
                },
            },
        };
        if found != expected {
            return Some(Some(WidthMismatch {
                site,
                expected,
                found,
            }));
        }
    }
    Some(None)
}

fn written_cast_width_mismatch(
    parts: &[WrittenCompoundPart],
    mut expected: CarrierWidth,
    mut site: &'static str,
) -> Option<Option<WidthMismatch>> {
    let (leaf, casts) = parts.split_last()?;
    for part in casts {
        let WrittenCompoundPart::Cast(encoding, source, destination) = part else {
            return None;
        };
        let found = CarrierWidth::of_machine_type(*destination);
        if found != expected {
            return Some(Some(WidthMismatch {
                site,
                expected,
                found,
            }));
        }
        expected = CarrierWidth::of_machine_type(*source);
        site = match encoding {
            MachineCastSpelling::Generic => "MachineIntegerCast operand",
            MachineCastSpelling::UInt32From64 => "64-to-32-bit conversion",
            MachineCastSpelling::UInt64FromInt64 => "64-bit conversion",
            _ => "32-to-64-bit conversion",
        };
    }
    let found = match leaf {
        WrittenCompoundPart::Leaf(WrittenWordSlot::Read(read, _)) => {
            CarrierWidth::of_load(read.written_read_parts().2)
        }
        WrittenCompoundPart::Atom(atom) => match atom.leaf() {
            WrittenMachineLeaf::Literal(format, _) => CarrierWidth::of_machine_type(format),
            WrittenMachineLeaf::Variable(_) => return Some(None),
            WrittenMachineLeaf::ThreadHandle(_) => CarrierWidth::Bits64,
        },
        _ => return None,
    };
    Some((found != expected).then_some(WidthMismatch {
        site,
        expected,
        found,
    }))
}

/// A `_Bool` constant outside `0..=1`: a `Bool` rides zero-extended in a
/// 32-bit carrier. An 8- or 16-bit value is a value of its own format, whose
/// constant is in range by construction.
pub(crate) fn narrow_constant_out_of_range(value: &ProgramValue) -> Option<NarrowRangeViolation> {
    let ProgramValue::Bool(term) = value else {
        return None;
    };
    // A `Bool` constant is the `uint8` constant 0 or 1 (rule C1).
    let (MachineIntegerType::UInt8, bits) = term.written_literal_bits()? else {
        return None;
    };
    (bits > 1).then_some(NarrowRangeViolation {
        site: "ProgramValue::Bool",
        bits: u32::try_from(bits).expect("an 8-bit constant"),
    })
}

/// A `Bool` constant whose carrier word lies outside its range.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct NarrowRangeViolation {
    pub(crate) site: &'static str,
    pub(crate) bits: u32,
}

impl std::fmt::Display for NarrowRangeViolation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{}: constant carrier word {:#x} is outside its type's range",
            self.site, self.bits
        )
    }
}

/// Every refusal for a value: its widths, then a `Bool` constant's range.
pub(crate) fn value_mismatch(value: &ProgramValue) -> Option<String> {
    value_width_mismatch(value)
        .map(|mismatch| mismatch.to_string())
        .or_else(|| narrow_constant_out_of_range(value).map(|violation| violation.to_string()))
}

fn value_site(value: &ProgramValue) -> &'static str {
    match value.numeric_value() {
        ProgramValue::PointerInteger(_) => unreachable!("numeric projection"),
        ProgramValue::Bool(_) => "ProgramValue::Bool",
        ProgramValue::Int8(_) => "ProgramValue::Int8",
        ProgramValue::Int16(_) => "ProgramValue::Int16",
        ProgramValue::Int32(_) => "ProgramValue::Int32",
        ProgramValue::UInt8(_) => "ProgramValue::UInt8",
        ProgramValue::UInt16(_) => "ProgramValue::UInt16",
        ProgramValue::UInt32(_) => "ProgramValue::UInt32",
        ProgramValue::Int64(_) => "ProgramValue::Int64",
        ProgramValue::UInt64(_) => "ProgramValue::UInt64",
        ProgramValue::Int128(_) => "ProgramValue::Int128",
        ProgramValue::UInt128(_) => "ProgramValue::UInt128",
        ProgramValue::Float32(_) => "ProgramValue::Float32",
        ProgramValue::Float64(_) => "ProgramValue::Float64",
        ProgramValue::Void | ProgramValue::Pointer(_) | ProgramValue::Parameter(_) => {
            "ProgramValue"
        }
    }
}

/// Where a condition's operands disagree with the width its comparison
/// names, or with themselves.
fn stored_condition_width_mismatch(condition: &StoredConditionTerm) -> Option<WidthMismatch> {
    condition_width_mismatch(condition.producer_view())
}

fn condition_width_mismatch(condition: BooleanOperandView<'_>) -> Option<WidthMismatch> {
    condition.fold_connectives(
        |leaf| {
            if leaf.constant().is_some()
                || leaf.variable().is_some()
                || leaf.call_name().is_some()
                || leaf.is_integer_comparison()
            {
                None
            } else if let Some((format, operation, operands)) = leaf.overflow() {
                overflow_width_mismatch(format, operation, operands)
            } else {
                let (format, relation, operands) = leaf.comparison()?;
                comparison_width_mismatch(format, relation, operands)
            }
        },
        |children| children.into_iter().flatten().next(),
        |children| children.into_iter().flatten().next(),
    )
}

/// A child of an operator retains its carrier independently of the
/// operator's result type. Read it without materializing the operator.
fn float_operation_width(format: KernelFloatType, operands: &[KernelTerm]) -> WidthResult {
    let (site, width) = match format {
        KernelFloatType::Float32 => ("float32 operator", CarrierWidth::Bits32),
        KernelFloatType::Float64 => ("float64 operator", CarrierWidth::Bits64),
    };
    for operand in operands {
        expect_operand(site, width, MachineOperandView::Shared(operand))?;
    }
    Ok(Some(width))
}

/// The carrier width a term implies, `None` where nothing in the term fixes
/// it (a bare variable, a pointer address, a function application), or the
/// first place its widths disagree.
pub(crate) fn term_width(operand: MachineOperandView<'_>) -> WidthResult {
    let root = match operand {
        MachineOperandView::Old(term) => return written_width(term),
        MachineOperandView::Shared(root) => root,
    };
    match root.node() {
        KernelTermNode::MachineBinary { .. } | KernelTermNode::MachineUnary { .. } => {
            note_width_read();
            operator_width(operand)
        }
        KernelTermNode::Match(_)
        | KernelTermNode::Variable(_)
        | KernelTermNode::IntegerAddress { .. }
        | KernelTermNode::Call { .. } => Ok(None),
        KernelTermNode::ThreadHandle(_) | KernelTermNode::ApplicationCount(_) => {
            Ok(Some(CarrierWidth::Bits64))
        }
        KernelTermNode::MachineCast {
            encoding,
            source,
            destination,
            operand,
        } => cast_width(
            *encoding,
            *source,
            *destination,
            MachineOperandView::Shared(operand),
        ),
        KernelTermNode::BoolCast {
            destination,
            operand,
        } => {
            condition_width_mismatch(BooleanOperandView::Shared(operand)).map_or(Ok(()), Err)?;
            Ok(Some(CarrierWidth::of_machine_type(*destination)))
        }
        KernelTermNode::If {
            arguments: [guard, yes, no],
        } => choice_width(
            BooleanOperandView::Shared(guard),
            [yes, no].map(MachineOperandView::Shared),
        ),
        KernelTermNode::Fold(fold) => {
            fold_width(fold.arguments.each_ref().map(MachineOperandView::Shared))
        }
        KernelTermNode::MachineWordCall { arguments, .. } => {
            for argument in arguments {
                term_width(MachineOperandView::Shared(argument))?;
            }
            Ok(None)
        }
        KernelTermNode::MemoryLoad { kind, .. } => Ok(Some(CarrierWidth::of_load(*kind))),
        KernelTermNode::IntegerToMachine { destination, .. } => {
            Ok(Some(CarrierWidth::of_machine_type(*destination)))
        }
        KernelTermNode::MachineLiteral(_) => Ok(Some(CarrierWidth::of_machine_type(
            operand.written_literal_bits().expect("machine literal").0,
        ))),
        KernelTermNode::FloatLiteral { carrier, .. } => {
            Ok(Some(CarrierWidth::of_machine_type(*carrier)))
        }
        KernelTermNode::FloatRead(_) => {
            let format = FloatOperandView::Shared(root).format();
            Ok(Some(CarrierWidth::of_load(format.load_kind())))
        }
        KernelTermNode::FloatBinary { .. } | KernelTermNode::FloatNegate { .. } => {
            float_operation_width(FloatOperandView::Shared(root).format(), root.children())
        }
        // A numeric conversion has the width contract of a one-argument
        // application. Check its input internally without assigning its
        // carrier to the result.
        KernelTermNode::FloatConvert { operand, .. } => {
            term_width(MachineOperandView::Shared(operand))?;
            Ok(None)
        }
        KernelTermNode::FloatCall(_) => Ok(None),
        KernelTermNode::ObservedArgument(_)
        | KernelTermNode::CallArgument(_)
        | KernelTermNode::NativeDescriptor(_)
            if let Some(source) = FloatOperandView::argument_root(root) =>
        {
            term_width(MachineOperandView::Shared(source))
        }
        node if let Some(slot) = node.written_word_slot() => slot_width(slot),
        node if let Some((_, slots)) = node.written_word_slots() => call_width(slots),
        // TODO(M5-delete): opaque machine inputs still supply written operands.
        _ => written_width(&operand.written_predicate_operand()),
    }
}

fn call_width(slots: &[crate::kernel::WrittenWordSlot]) -> WidthResult {
    for slot in slots {
        slot_width(slot)?;
    }
    Ok(None)
}

fn slot_width(slot: &crate::kernel::WrittenWordSlot) -> WidthResult {
    use crate::kernel::WrittenWordSlot as Slot;
    use crate::kernel::execution_value::WrittenOperandLeaf as Leaf;
    match slot {
        Slot::Produced(value) => term_width(value.operand_view()),
        Slot::Call(call) => call_width(call.parts().1),
        Slot::MixedCall(_) | Slot::Address(..) | Slot::Leaf(Leaf::Variable(_), _) => Ok(None),
        Slot::Leaf(Leaf::Shared(_), _) => Ok(Some(CarrierWidth::Bits64)),
        Slot::Leaf(Leaf::Literal(leaf), _) => {
            Ok(Some(CarrierWidth::of_machine_type(leaf.literal_bits().0)))
        }
        Slot::Read(read, _) => Ok(Some(CarrierWidth::of_load(read.borrowed_identity().1))),
        Slot::IntegerConversion(_, destination, _) => {
            Ok(Some(CarrierWidth::of_machine_type(*destination)))
        }
        Slot::BoolCast(destination, guard, _) => {
            stored_condition_width_mismatch(guard).map_or(Ok(()), Err)?;
            Ok(Some(CarrierWidth::of_machine_type(*destination)))
        }
        Slot::Float(root) => term_width(MachineOperandView::Shared(root)),
        Slot::Compound(_) => written_width(slot.written()),
    }
}

fn operator_width(operand: MachineOperandView<'_>) -> WidthResult {
    use CarrierWidth::{Bits32, Bits64};
    if let Some((format, op, [left, right])) = operand.binary() {
        if format.format().bits() == 32 {
            expect_operand("32-bit operator", Bits32, left)?;
            expect_operand("32-bit operator", Bits32, right)?;
            return Ok(Some(Bits32));
        }
        let width = machine_operator_width(
            "format-carrying binary operator",
            format,
            is_native_narrow_operator(op),
        )?;
        let (site, shift_site) = if width == Bits64 {
            ("64-bit operator", "64-bit shift")
        } else {
            ("narrow operator", "narrow shift")
        };
        // C promotes a shift count separately. A narrow count is a 32-bit word.
        if matches!(op, MachineBinaryOp::ShiftLeft | MachineBinaryOp::ShiftRight) {
            if width == Bits64 {
                term_width(right)?;
            } else {
                expect_operand("narrow shift count", Bits32, right)?;
            }
            expect_operand(shift_site, width, left)?;
        } else {
            expect_operand(site, width, left)?;
            expect_operand(site, width, right)?;
        }
        return Ok(Some(width));
    }
    let (format, op, child) = operand.unary().expect("unary operator");
    let (width, site) = if format.format().bits() == 32 {
        (Bits32, "32-bit operator")
    } else {
        let width = machine_operator_width(
            "format-carrying unary operator",
            format,
            op == crate::kernel::MachineUnaryOp::BitwiseNot,
        )?;
        (
            width,
            if width == Bits64 {
                "64-bit operator"
            } else {
                "narrow operator"
            },
        )
    };
    expect_operand(site, width, child)?;
    Ok(Some(width))
}

fn overflow_width_mismatch(
    format: MachineIntegerType,
    operation: OverflowOperation,
    operands: [MachineOperandView<'_>; 2],
) -> Option<WidthMismatch> {
    predicate_operand_width_mismatch(format, operation == OverflowOperation::ShiftLeft, operands)
}

fn comparison_width_mismatch(
    format: MachineIntegerType,
    relation: CompareRelation,
    operands: [MachineOperandView<'_>; 2],
) -> Option<WidthMismatch> {
    // A load equation written as word32 equality names the load's value
    // at its actual width. The two sides must agree with each other.
    if matches!(
        format,
        MachineIntegerType::Int32 | MachineIntegerType::UInt32
    ) && relation == CompareRelation::Equal
        && operands.iter().any(|word| word.read_kind().is_some())
    {
        let [left, right] = operands;
        return term_width(left)
            .and_then(|left| unify("load equation", left, term_width(right)?))
            .err();
    }
    predicate_operand_width_mismatch(format, false, operands)
}

fn predicate_operand_width_mismatch(
    format: MachineIntegerType,
    shift: bool,
    operands: [MachineOperandView<'_>; 2],
) -> Option<WidthMismatch> {
    use CarrierWidth::{Bits32, Bits64, Bits128};
    let (width, site, shift_site) = match CarrierWidth::of_bits(format.format().bits()) {
        Bits32 => (Bits32, "32-bit comparison", "32-bit shift overflow"),
        Bits64 => (Bits64, "64-bit comparison", "64-bit shift overflow"),
        Bits128 => (Bits128, "128-bit comparison", "128-bit shift overflow"),
        CarrierWidth::Bits8 => (
            CarrierWidth::Bits8,
            "8-bit comparison",
            "8-bit shift overflow",
        ),
        CarrierWidth::Bits16 => (
            CarrierWidth::Bits16,
            "16-bit comparison",
            "16-bit shift overflow",
        ),
    };
    // A shift count may have any width; the shifted operand has the
    // format's.
    if shift {
        let [left, right] = operands;
        return term_width(right)
            .err()
            .or_else(|| expect_operand(shift_site, width, left).err());
    }
    operands
        .into_iter()
        .find_map(|word| expect_operand(site, width, word).err())
}

/// Debug builds refuse a value or condition whose widths disagree where it
/// enters the kernel's state: a condition assumed into a fact context, a
/// value an expression evaluates to, and a value stored to memory. Release
/// builds skip the check.
#[track_caller]
pub(crate) fn debug_assert_widths<M: std::fmt::Display>(
    hook: &str,
    mismatch: impl FnOnce() -> Option<M>,
    subject: &dyn std::fmt::Debug,
) {
    if cfg!(debug_assertions)
        && let Some(mismatch) = mismatch()
    {
        let mut subject = format!("{subject:?}");
        subject.truncate(2000);
        panic!("integer width mismatch at {hook}: {mismatch}\nin {subject}");
    }
}

#[cfg(test)]
mod tests;
