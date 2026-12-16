//! Typed fixtures for scalar operands, operators, calls and folds.

use super::machine_variable;
use crate::kernel::{KernelTerm, MachineIntegerType, Variable};

/// A `uint32` variable producer.
pub(crate) fn uint32_var(variable: Variable) -> KernelTerm {
    machine_variable(MachineIntegerType::UInt32, variable)
}

/// An `int64` variable producer.
pub(crate) fn int64_var(variable: Variable) -> KernelTerm {
    machine_variable(MachineIntegerType::Int64, variable)
}

/// A read of `kind` at the selected point and address, observed at `format`.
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

/// The unfolded machine operator at its declared format. A shift count keeps
/// its own format, and every other operand takes the operator's format.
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

/// Build `binary_root!(Int32, Add, left, right)`,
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

/// Apply the UInt64 constructor's folding rules to two producers.
pub(crate) fn uint64_binary(
    op: crate::kernel::MachineBinaryOp,
    left: KernelTerm,
    right: KernelTerm,
) -> KernelTerm {
    use crate::kernel::MachineOperandView::Shared;
    KernelTerm::machine_binary_folded(
        MachineIntegerType::UInt64,
        op,
        [Shared(&left), Shared(&right)],
    )
}

/// An `int32` sum with constant folding and identity simplifications.
pub(crate) fn folded_add(left: KernelTerm, right: KernelTerm) -> KernelTerm {
    use crate::kernel::MachineOperandView::Shared;
    KernelTerm::machine_add_folded32(MachineIntegerType::Int32, [Shared(&left), Shared(&right)])
}

/// An `int32` difference with constant folding and identity simplifications.
pub(crate) fn folded_subtract(left: KernelTerm, right: KernelTerm) -> KernelTerm {
    use crate::kernel::MachineOperandView::Shared;
    KernelTerm::machine_subtract_folded32(
        MachineIntegerType::Int32,
        [Shared(&left), Shared(&right)],
    )
}

/// An `int32` product with constant folding and identity simplifications.
pub(crate) fn folded_multiply(left: KernelTerm, right: KernelTerm) -> KernelTerm {
    use crate::kernel::MachineOperandView::Shared;
    KernelTerm::machine_multiply_folded32(
        MachineIntegerType::Int32,
        [Shared(&left), Shared(&right)],
    )
}

/// A read at its decoded format. A 64-bit read uses `int64`.
pub(crate) fn read_word(
    point: impl Into<crate::kernel::ProgramPoint>,
    address: impl Into<Box<crate::kernel::Address>>,
    kind: crate::kernel::LoadKind,
) -> KernelTerm {
    let format = kind.written_integer_format().expect("an integer read");
    read_root(format, point, address, kind)
}

/// Name an integer read and keep the defining read at the observed format.
pub(crate) fn name_integer_read(root: &KernelTerm) -> (Variable, KernelTerm) {
    let crate::kernel::KernelType::Program(ty) = root.ty() else {
        panic!("expected a machine read")
    };
    let format = MachineIntegerType::from_program_type(*ty).expect("an integer read");
    let read = root
        .held_written_machine_read()
        .expect("selected integer read");
    let (name, definition) = crate::kernel::eval::name_written_load(&read);
    (
        name,
        KernelTerm::from_owned_machine_read(format, definition),
    )
}

/// Select an integer read from a memory state with no enclosing program point.
pub(crate) fn canonical_load(
    memory: crate::kernel::SharedMemory,
    address: &crate::kernel::Address,
    kind: crate::kernel::LoadKind,
) -> KernelTerm {
    let read = crate::kernel::eval::canonical_read_of_load(memory, address, kind);
    KernelTerm::from_owned_machine_read(
        kind.written_integer_format().expect("an integer read"),
        read,
    )
}

/// Select the version point of an integer read at a program point.
pub(crate) fn canonical_load_at(
    point: &crate::kernel::ProgramPoint,
    address: &crate::kernel::Address,
    kind: crate::kernel::LoadKind,
) -> KernelTerm {
    let read = crate::kernel::eval::canonical_read_at(point, address, kind);
    KernelTerm::from_owned_machine_read(
        kind.written_integer_format().expect("an integer read"),
        read,
    )
}

/// Convert an Integer producer at its declared destination.
pub(crate) fn integer_to_machine(
    destination: MachineIntegerType,
    value: impl Into<crate::kernel::SharedIntegerTerm>,
) -> KernelTerm {
    KernelTerm::integer_to_machine(destination, value.into().root().clone())
        .expect("an Integer operand")
}

/// A conditional with the declared format of its first branch.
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

/// Build the cast at the source and destination fixed by its spelling.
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

/// A Click call observed at the declared result format.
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

/// Exercise a written argument independently of a surrounding application.
pub(crate) fn written_slot(format: MachineIntegerType, argument: KernelTerm) -> KernelTerm {
    let slot = crate::kernel::WrittenWordSlot::rewritten_argument(argument)
        .expect("a written machine argument");
    KernelTerm::from_written_word_slot(format, slot)
}

pub(in crate::kernel) fn written_mixed_slots(
    format: MachineIntegerType,
    name: &str,
    slots: impl IntoIterator<Item = crate::kernel::ApplicationSlot>,
    declared: crate::kernel::DeclaredResultType,
) -> KernelTerm {
    KernelTerm::from_written_word_slot(
        format,
        crate::kernel::WrittenWordSlot::mixed_slot_fixture(name.into(), slots, declared),
    )
}

pub(crate) fn written_mixed_call(
    format: MachineIntegerType,
    name: &str,
    arguments: Vec<crate::kernel::PureFunctionArgument>,
    declared: crate::kernel::DeclaredResultType,
) -> KernelTerm {
    KernelTerm::written_mixed_call(format, name.into(), arguments, declared)
}

/// An opaque call whose single argument has its own declared result and
/// ordered arguments of potentially different sorts.
/// Keep scalar inputs in their retained slots for tests that also exercise
/// the same arguments supplied as shared producers.
pub(crate) fn retained_scalar_application(
    name: &str,
    values: impl IntoIterator<Item = crate::kernel::ProgramValue>,
) -> crate::kernel::SharedPureApplication {
    let slots: Vec<_> = values
        .into_iter()
        .map(crate::kernel::ApplicationSlot::scalar_fixture)
        .collect();
    crate::kernel::SharedPureApplication::retained_slot_fixture(
        name.into(),
        &slots,
        crate::kernel::DeclaredResultType::none(),
    )
}

/// The same retained scalar at a declared call and inside an unsized word slot.
pub(crate) fn wrapped_scalar_call(
    format: MachineIntegerType,
    outer: &str,
    name: &str,
    first: crate::kernel::PureFunctionArgument,
    word: crate::kernel::ProgramValue,
) -> (crate::kernel::SharedPureApplication, KernelTerm) {
    use crate::kernel::ApplicationSlot;

    let slots = [
        ApplicationSlot::new(first),
        ApplicationSlot::scalar_fixture(word),
    ];
    let application = crate::kernel::SharedPureApplication::slot_fixture(name.into(), &slots);
    let wrapped = word_call_with_mixed_slots(
        format,
        outer,
        name,
        slots,
        crate::kernel::DeclaredResultType::int32(),
    );
    (application, wrapped)
}

pub(in crate::kernel) fn word_call_with_mixed_slots(
    format: MachineIntegerType,
    outer: &str,
    inner: &str,
    slots: impl IntoIterator<Item = crate::kernel::ApplicationSlot>,
    declared: crate::kernel::DeclaredResultType,
) -> KernelTerm {
    let slot = crate::kernel::WrittenWordSlot::mixed_slot_fixture(inner.into(), slots, declared);
    KernelTerm::written_word_call(format, outer.into(), [slot])
}

pub(crate) fn word_call_with_mixed_argument(
    format: MachineIntegerType,
    outer: &str,
    inner: &str,
    arguments: Vec<crate::kernel::PureFunctionArgument>,
    declared: crate::kernel::DeclaredResultType,
) -> KernelTerm {
    let slot = crate::kernel::WrittenWordSlot::mixed_call(inner.into(), arguments, declared);
    KernelTerm::written_word_call(format, outer.into(), [slot])
}

/// The inner application in an unsized slot has no independent result type.
pub(crate) fn nested_word_call(
    format: MachineIntegerType,
    outer: &str,
    inner: &str,
    arguments: impl IntoIterator<Item = KernelTerm>,
) -> KernelTerm {
    use crate::kernel::WrittenWordSlot;
    let slots = arguments.into_iter().map(|argument| {
        WrittenWordSlot::rewritten_argument(argument).expect("written word argument")
    });
    KernelTerm::written_word_call(
        format,
        outer.into(),
        [WrittenWordSlot::untyped_call(inner.into(), slots)],
    )
}

/// Select the written slots of a call for an Integer observation.
pub(crate) fn selected_word_call(
    format: MachineIntegerType,
    root: &KernelTerm,
) -> crate::kernel::SharedMachineIntegerTerm {
    crate::kernel::SharedMachineIntegerTerm::from_selected_word_call(format, root)
        .expect("a call with an unsized argument")
}

/// An opaque call with written argument slots, each retaining a machine producer.
pub(crate) fn written_word_call(
    format: MachineIntegerType,
    name: impl Into<String>,
    arguments: impl IntoIterator<Item = KernelTerm>,
) -> KernelTerm {
    let slots = arguments.into_iter().map(|root| {
        let word = crate::kernel::StoredMachineTerm::from_root(root).expect("machine argument");
        crate::kernel::WrittenWordSlot::from(word)
    });
    KernelTerm::written_word_call(format, name.into(), slots)
}

/// A typed opaque call whose arguments are machine roots.
/// Use [`written_word_call`] to exercise the distinct unsized argument slots.
pub(crate) fn word_call(
    format: MachineIntegerType,
    name: impl Into<String>,
    arguments: Vec<KernelTerm>,
) -> KernelTerm {
    KernelTerm::machine_word_call(format, name.into(), arguments)
}

/// An unreduced fold whose bounds, initial value and body are observed at `int32`.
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
