//! Root builders for the scalar leaves tests write most: a variable or a
//! literal at one machine format. Each builds the root the old constructor of
//! the same name retained (`OldMachineTerm::var` is an `int32` variable,
//! `OldMachineTerm::constant` an `int32` literal, and so on).

use super::{machine_literal, machine_variable};
use crate::kernel::{KernelTerm, MachineIntegerType, Variable};

/// An `int32` variable producer, the root `OldMachineTerm::var` retained.
pub(crate) fn int32_var(variable: Variable) -> KernelTerm {
    machine_variable(MachineIntegerType::Int32, variable)
}

/// A `uint32` variable producer.
pub(crate) fn uint32_var(variable: Variable) -> KernelTerm {
    machine_variable(MachineIntegerType::UInt32, variable)
}

/// An `int64` variable producer.
pub(crate) fn int64_var(variable: Variable) -> KernelTerm {
    machine_variable(MachineIntegerType::Int64, variable)
}

/// A `uint64` variable producer.
pub(crate) fn uint64_var(variable: Variable) -> KernelTerm {
    machine_variable(MachineIntegerType::UInt64, variable)
}

/// A `uint32` literal producer.
pub(crate) fn uint32_literal(bits: u32) -> KernelTerm {
    machine_literal(MachineIntegerType::UInt32, bits.into())
}

/// An `int64` literal producer.
pub(crate) fn int64_literal(value: i64) -> KernelTerm {
    machine_literal(MachineIntegerType::Int64, u128::from(value as u64))
}

/// The root of a read of `kind` at `address` in `point`'s memory, observed
/// at `format`: the root an `OldMachineTerm::read_named` word imports to at
/// that format.
pub(crate) fn read_root(
    format: MachineIntegerType,
    point: impl Into<crate::kernel::ProgramPoint>,
    address: impl Into<Box<crate::kernel::Address>>,
    kind: crate::kernel::LoadKind,
) -> KernelTerm {
    KernelTerm::from_owned_machine_read(
        format,
        crate::kernel::WrittenMachineRead::named(point.into(), address.into(), kind),
    )
}

/// The unfolded machine operator `left op right` at `format`: the root
/// `OldMachineTerm::written_binary` (`binary_node!`) retained. Each operand
/// is observed at the operator's format, except a shift count, which keeps
/// its own.
pub(crate) fn binary(
    format: MachineIntegerType,
    op: crate::kernel::MachineBinaryOp,
    left: KernelTerm,
    right: KernelTerm,
) -> KernelTerm {
    let right_format =
        crate::kernel::MachineOperandView::Shared(&right).binary_right_format(op, format);
    KernelTerm::machine_binary_shared_as(
        format,
        format,
        op,
        [
            left.with_machine_observation_type(format),
            right.with_machine_observation_type(right_format),
        ],
    )
}

/// The root form of `binary_node!`: `binary_root!(Int32, Add, left, right)`,
/// or at a format value, `binary_root!(@ format, Add, left, right)`.
macro_rules! binary_root {
    (@ $format:expr, $op:ident, $left:expr, $right:expr $(,)?) => {
        $crate::kernel::test_terms::binary($format, $crate::kernel::MachineBinaryOp::$op, $left, $right)
    };
    ($format:ident, $op:ident, $left:expr, $right:expr $(,)?) => {
        $crate::kernel::test_terms::binary_root!(@ $crate::kernel::MachineIntegerType::$format, $op, $left, $right)
    };
}
pub(crate) use binary_root;

/// `IntegerTerm::from_machine` of a root: a literal is its value at `format`,
/// and any other operand its observation at `format`.
pub(crate) fn integer_observation(
    format: MachineIntegerType,
    root: KernelTerm,
) -> Option<crate::kernel::IntegerTerm> {
    if let Some((_, bits)) = crate::kernel::MachineOperandView::Shared(&root).written_literal_bits()
    {
        let constant = crate::kernel::MachineIntegerConstant::from_term_bits(
            format.format(),
            bits & format.format().mask(),
        );
        return Some(crate::kernel::IntegerTerm::constant(constant.to_integer()));
    }
    crate::kernel::SharedMachineIntegerTerm::observe_shared(
        format,
        root.with_machine_observation_type(format),
    )
    .map(crate::kernel::IntegerTerm::Machine)
}

/// The folding `int32` sum, the root `OldMachineTerm::add` builds.
pub(crate) fn folded_add(left: KernelTerm, right: KernelTerm) -> KernelTerm {
    use crate::kernel::MachineOperandView::Shared;
    KernelTerm::machine_add_folded32(MachineIntegerType::Int32, [Shared(&left), Shared(&right)])
}

/// The folding `int32` difference, the root `OldMachineTerm::subtract` builds.
pub(crate) fn folded_subtract(left: KernelTerm, right: KernelTerm) -> KernelTerm {
    use crate::kernel::MachineOperandView::Shared;
    KernelTerm::machine_subtract_folded32(
        MachineIntegerType::Int32,
        [Shared(&left), Shared(&right)],
    )
}

/// The folding `int32` product, the root `OldMachineTerm::multiply` builds.
pub(crate) fn folded_multiply(left: KernelTerm, right: KernelTerm) -> KernelTerm {
    use crate::kernel::MachineOperandView::Shared;
    KernelTerm::machine_multiply_folded32(
        MachineIntegerType::Int32,
        [Shared(&left), Shared(&right)],
    )
}

/// [`read_root`] at the format `kind` decodes to (`int64` for a 64-bit
/// read): the root an `OldMachineTerm::read_named` word stands for.
pub(crate) fn read_word(
    point: impl Into<crate::kernel::ProgramPoint>,
    address: impl Into<Box<crate::kernel::Address>>,
    kind: crate::kernel::LoadKind,
) -> KernelTerm {
    let format = kind.written_integer_format().expect("an integer read");
    read_root(format, point, address, kind)
}

/// The conversion of the Integer `value` to `destination`, the root
/// `OldMachineTerm::IntegerToMachine` retained.
pub(crate) fn integer_to_machine(
    destination: MachineIntegerType,
    value: impl Into<crate::kernel::SharedIntegerTerm>,
) -> KernelTerm {
    KernelTerm::integer_to_machine(destination, value.into().root().clone())
        .expect("an Integer operand")
}

/// The choice `if condition { then_term } else { else_term }` at the format
/// of `then_term`, the root `OldMachineTerm::If` imports to.
pub(crate) fn machine_if(
    condition: &crate::kernel::StoredConditionTerm,
    then_term: KernelTerm,
    else_term: KernelTerm,
) -> KernelTerm {
    let crate::kernel::KernelType::Program(program) = then_term.ty() else {
        panic!("a machine branch");
    };
    let format = MachineIntegerType::from_program_type(*program).expect("a machine branch");
    KernelTerm::machine_if_shared(
        format,
        [
            condition.kernel_operand(),
            then_term.with_machine_observation_type(format),
            else_term.with_machine_observation_type(format),
        ],
    )
}

/// The integral conversion of `value` from `source` to `destination`, the
/// root `OldMachineTerm::machine_integer_cast` (and `sign_cast32`) builds: a
/// literal folds, a 32-to-64-bit extension has its typed spelling, and a
/// narrowing chain of 32-bit conversions collapses.
pub(crate) fn machine_cast(
    source: MachineIntegerType,
    destination: MachineIntegerType,
    value: KernelTerm,
) -> KernelTerm {
    value
        .with_machine_observation_type(source)
        .checking_machine_cast(source, destination)
}

/// The conversion node of `value` with a legacy per-pair `spelling`, unfolded:
/// the root `OldMachineTerm::legacy_cast` retained.
pub(crate) fn legacy_cast(
    spelling: crate::kernel::MachineCastSpelling,
    value: KernelTerm,
) -> KernelTerm {
    let (from, to) = spelling
        .legacy_formats()
        .expect("a legacy conversion spelling");
    KernelTerm::machine_cast_shared(
        spelling,
        from,
        to,
        value.with_machine_observation_type(from),
    )
}

/// The machine call `name(arguments)` of a Click function declared at
/// `declared`, the root `OldMachineTerm::ClickFunctionApplication` imports to
/// at its declared format.
pub(crate) fn click_call(
    name: impl Into<String>,
    arguments: Vec<crate::kernel::PureFunctionArgument>,
    declared: crate::kernel::DeclaredResultType,
) -> KernelTerm {
    let format = match declared.get() {
        Some(crate::kernel::KernelType::Program(program)) => {
            MachineIntegerType::from_program_type(*program).expect("a machine result")
        }
        _ => MachineIntegerType::Int32,
    };
    crate::kernel::KernelTermImport::default().machine_call(
        format,
        &crate::kernel::SharedPureApplication::intern_carried(name.into(), arguments, declared),
    )
}

/// The typed opaque machine call `name(arguments)` at `format`
/// (`KernelTermNode::MachineWordCall`). It is not the written word call an
/// old `PureFunctionApplication` or `opaque_conversion` imports to: the two
/// export and convert differently, so a test of that written form needs it.
pub(crate) fn word_call(
    format: MachineIntegerType,
    name: impl Into<String>,
    arguments: Vec<KernelTerm>,
) -> KernelTerm {
    KernelTerm::machine_word_call(format, name.into(), arguments)
}

/// The `int32` fold `fold accumulator, item in start..end from initial: body`,
/// the root an `OldMachineTerm::RangeFold` of `int32` operands imports to.
pub(crate) fn int32_range_fold(
    accumulator: Variable,
    item: Variable,
    [start, end, initial, body]: [KernelTerm; 4],
) -> KernelTerm {
    let int32 = |root: KernelTerm| root.with_machine_observation_type(MachineIntegerType::Int32);
    crate::kernel::KernelFold::new(
        crate::kernel::KernelFoldIndex::Int32,
        accumulator,
        item,
        [int32(start), int32(end), int32(initial), int32(body)],
    )
    .expect("an int32 fold")
    .into_term()
}
