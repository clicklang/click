//! Producer casts preserve the language conversion table's written term.
use super::*;
use crate::kernel::MachineCastSpelling as E;

pub(in crate::kernel::spec) fn cast(value: &SpecValue, target: ProgramType) -> Option<KernelTerm> {
    cast_in_evaluation(value, target, true)
}

pub(in crate::kernel::spec) fn cast_in_evaluation(
    value: &SpecValue,
    target: ProgramType,
    retain_other_results: bool,
) -> Option<KernelTerm> {
    if value.program_type() == ProgramType::Bool
        && let Some(destination) = MachineIntegerType::from_program_type(target)
    {
        let guard = if let SpecValue::Shared(root) = value
            && (retain_other_results || root.ty() == &KernelType::Bool)
            && let Some(truth) = value.boolean()
        {
            truth
        } else {
            let native = value.native();
            let ProgramValue::Bool(word) = native.as_ref() else {
                return None;
            };
            word.truth()
        };
        return Some(KernelTerm::boolean_cast(destination, guard));
    }
    // A comparison of written words is filed as a machine predicate.
    // Its native input keeps that spelling across the whole cast chain.
    if !retain_other_results || matches!(value, SpecValue::Native(_)) {
        return None;
    }
    if let Some(result) = float_producing_cast(value, target) {
        return Some(result);
    }
    cast_signedness(value, target)
        .or_else(|| cast_widening(value, target))
        .or_else(|| cast_narrowing(value, target))
        .or_else(|| cast_wide(value, target))
}

/// Execution's modulo conversion folds its source at the written width before
/// building the destination. Checked Boolean conversions have no range debt.
pub(in crate::kernel) fn execution_machine_cast(
    value: &SpecValue,
    destination: MachineIntegerType,
    mode: IntegerCastMode,
) -> Option<KernelTerm> {
    if destination.format().bits() > 64 {
        return None;
    }
    if mode == IntegerCastMode::UInt64BitsToInt64 {
        use MachineIntegerType as T;
        let (T::UInt64, root) = value.machine()? else {
            return None;
        };
        if destination != T::Int64 || !root.is_shared_machine_operand() {
            return None;
        }
        return match root.node() {
            KernelTermNode::MachineCast {
                encoding: E::UInt64FromInt64 | E::UInt64From32 | E::UInt64FromInt32,
                ..
            } => Some(cast_root(root, T::UInt64, T::Int64)),
            // A binary producer records its own operation format. Read its
            // result at the signed type just as an explicit proof cast does,
            // without wrapping the same bits in a second conversion.
            _ if MachineOperandView::Shared(root).binary().is_some() => {
                Some(cast_root(root, T::UInt64, T::Int64))
            }
            KernelTermNode::MachineLiteral(_)
            | KernelTermNode::Variable(_)
            | KernelTermNode::MemoryLoad { .. } => {
                Some(root.checking_machine_cast_preserving_sign_pairs(T::UInt64, T::Int64))
            }
            node if owns_written_read(node) => {
                Some(root.checking_machine_cast_preserving_sign_pairs(T::UInt64, T::Int64))
            }
            KernelTermNode::If { arguments }
                if crate::kernel::BooleanOperandView::Shared(&arguments[0])
                    .constant()
                    .is_none() =>
            {
                Some(root.checking_machine_cast_preserving_sign_pairs(T::UInt64, T::Int64))
            }
            _ => None,
        };
    }
    let target = destination.program_type();
    if mode == IntegerCastMode::Standard
        && value.program_type() == target
        && !value.is_pointer_integer()
        && let Some(root) = value.shared()
        && root.is_shared_machine_operand()
    {
        return Some(root.clone());
    }
    if value.program_type() == ProgramType::Bool
        && matches!(
            mode,
            IntegerCastMode::Standard
                | IntegerCastMode::CConversion
                | IntegerCastMode::ResultConversion
                | IntegerCastMode::Modulo
        )
    {
        return cast_in_evaluation(value, target, false);
    }
    if !matches!(
        mode,
        IntegerCastMode::Modulo | IntegerCastMode::CConversion | IntegerCastMode::ResultConversion
    ) {
        return None;
    }
    let (source, operand) = value.machine()?;
    if source.format().bits() > 64 {
        return None;
    }
    // Rust and C++20 fold a literal before applying the word conversion.
    // C applies the conversion table directly, including its literal spelling.
    if mode == IntegerCastMode::Modulo
        && let Some(constant) = MachineOperandView::Shared(operand)
            .written_literal()
            .and_then(|literal| literal.constant_at(source))
    {
        let bits = constant.convert_modulo(destination.format()).bits();
        return Some(KernelTerm::machine_word(destination, bits));
    }
    if source == destination {
        return operand.is_shared_machine_operand().then(|| operand.clone());
    }
    cast_operand(operand, source, destination)
}

/// Float-producing conversions preserve shared operands. Float-to-integer
/// conversion keeps the existing finite/range-obligation producer boundary.
fn float_producing_cast(value: &SpecValue, target: ProgramType) -> Option<KernelTerm> {
    KernelFloatType::from_program_type(target)?;
    let root = value.shared()?;
    let source = value.program_type();
    if let Some(float) = value.float() {
        if source == target {
            return Some(root.clone());
        }
        if let Some(bits) = float.constant_bits() {
            let literal = float.format().literal_from_bits(bits);
            return KernelTerm::numeric_conversion_folded(source, target, literal).ok();
        }
    } else {
        let format = MachineIntegerType::from_program_type(source)?;
        if format.format().bits() > 64
            || !root.is_shared_machine_operand()
            || root.machine_constant_reading().is_some()
        {
            // The existing literal producer owns integer rounding. Its native
            // input is a scalar result, not a symbolic prefix to reconstruct.
            return None;
        }
    }
    KernelTerm::numeric_float_convert(target, source, root.clone()).ok()
}

/// Narrowing retains the existing modular truncation and low-word rules.
pub(in crate::kernel::spec) fn cast_narrowing(
    value: &SpecValue,
    target: ProgramType,
) -> Option<KernelTerm> {
    let (source, operand) = value.machine()?;
    let destination = MachineIntegerType::from_program_type(target)?;
    if source.format().bits() <= destination.format().bits() || source.format().bits() > 64 {
        return None;
    }
    cast_operand(operand, source, destination)
}

/// Widen at the source operand's written signedness.
pub(in crate::kernel::spec) fn cast_widening(
    value: &SpecValue,
    target: ProgramType,
) -> Option<KernelTerm> {
    let (source, operand) = value.machine()?;
    let destination = MachineIntegerType::from_program_type(target)?;
    if source.format().bits() >= destination.format().bits() || destination.format().bits() > 64 {
        return None;
    }
    cast_operand(operand, source, destination)
}

/// Same-width signedness conversions preserve the written sign-cast pair.
pub(in crate::kernel::spec) fn cast_signedness(
    value: &SpecValue,
    target: ProgramType,
) -> Option<KernelTerm> {
    let (source, operand) = value.machine()?;
    let destination = MachineIntegerType::from_program_type(target)?;
    if source == destination
        || source.format().bits() != destination.format().bits()
        || source.format().bits() > 64
    {
        return None;
    }
    cast_operand(operand, source, destination)
}

/// A cast uses the supplied producer, including its exact read handle.
fn cast_operand(
    root: &KernelTerm,
    source: MachineIntegerType,
    destination: MachineIntegerType,
) -> Option<KernelTerm> {
    root.is_shared_machine_operand()
        .then(|| cast_root(root, source, destination))
}

fn owns_written_read(node: &KernelTermNode) -> bool {
    matches!(
        node.written_word_slot(),
        Some(crate::kernel::WrittenWordSlot::Read(..))
    )
}

/// Expose a stored operator to the cast reductions. Leave exact leaves,
/// reads and calls in their slots so the cast keeps its selected input.
fn conversion_operand(
    root: &KernelTerm,
    source: MachineIntegerType,
) -> std::borrow::Cow<'_, KernelTerm> {
    use crate::kernel::WrittenWordSlot;
    use std::borrow::Cow;
    let root = root.retained_observation_producer();
    match root.node().written_word_slot() {
        Some(slot @ (WrittenWordSlot::Compound(_) | WrittenWordSlot::Produced(_))) => {
            Cow::Owned(slot.opened(source))
        }
        _ => Cow::Borrowed(root),
    }
}

/// Cast a machine root whose source format is already known. Value-level
/// conversion policies and their domain checks belong to the caller.
pub(in crate::kernel) fn cast_root(
    root: &KernelTerm,
    source: MachineIntegerType,
    destination: MachineIntegerType,
) -> KernelTerm {
    let operand = conversion_operand(root, source);
    let root = operand.as_ref();
    if matches!(root.node(), KernelTermNode::MachineLiteral(_)) {
        return root.cast_written_literal(source, destination);
    }
    let result = if source.format().bits() < 64 {
        // Producer syntax keeps the native constructor's inverse sign pair;
        // checking is allowed a different numeric reading of that pair.
        root.checking_machine_cast_preserving_sign_pairs(source, destination)
    } else if destination == MachineIntegerType::Int64 {
        // Match int64_from_uint64_bits, including its selected extension roots.
        match root.node() {
            KernelTermNode::MachineCast {
                encoding: E::UInt64FromInt64,
                operand,
                ..
            } => operand.clone(),
            KernelTermNode::MachineCast {
                encoding: E::UInt64From32,
                operand,
                ..
            } => {
                operand.checking_legacy_machine_conversion(MachineIntegerType::UInt32, destination)
            }
            KernelTermNode::MachineCast {
                encoding: E::UInt64FromInt32,
                operand,
                ..
            } => operand.checking_legacy_machine_conversion(MachineIntegerType::Int32, destination),
            _ => root.clone(),
        }
    } else {
        root.checking_legacy_machine_conversion(source, destination)
    };
    result.with_machine_observation_type(destination)
}

/// The bounded 128-bit profile uses the same modular generic cast as the
/// language conversion table, admitting only its existing typed operands.
fn cast_wide(value: &SpecValue, target: ProgramType) -> Option<KernelTerm> {
    let SpecValue::Shared(root) = value else {
        return None;
    };
    let source = MachineIntegerType::from_program_type(value.program_type())?;
    let destination = MachineIntegerType::from_program_type(target)?;
    if source == destination
        || (source.format().bits() != 128 && destination.format().bits() != 128)
        || !root.is_shared_machine_operand()
        || !MachineOperandView::Shared(root).accepts_cast_operand(source)
    {
        return None;
    }
    Some(
        conversion_operand(root, source)
            .checking_machine_cast_preserving_sign_pairs(source, destination),
    )
}

#[test]
fn signed_quotient_reading_matches_the_explicit_cast() {
    use crate::kernel::{ExecutionValue, MachineBinaryOp, test_terms};
    use MachineIntegerType as T;

    let _session = crate::kernel::VerificationSession::enter();
    let value = test_terms::uint64_binary(
        MachineBinaryOp::Divide,
        test_terms::uint64_var(Variable(995_854)),
        test_terms::uint64_literal(3),
    );
    let expected = cast_root(&value, T::UInt64, T::Int64);
    let result = execution_machine_cast(
        &ExecutionValue::Shared(value),
        T::Int64,
        IntegerCastMode::UInt64BitsToInt64,
    );
    assert_eq!(result, Some(expected));
}

#[test]
fn execution_cast_reverses_a_stored_reinterpretation_without_writing_the_operand() {
    use crate::kernel::{ExecutionValue, KernelTermExport};
    use MachineIntegerType as T;
    let _session = crate::kernel::VerificationSession::enter();
    let original = crate::kernel::test_terms::uint64_var(Variable(997_659));
    let signed = KernelTerm::fixture_written_cast(T::UInt64, T::Int64, original.clone());
    let input = ExecutionValue::Shared(signed.clone());
    let exports = KernelTermExport::machine_export_count();
    assert!(!signed.written_compound_has_native_output());
    assert_eq!(
        execution_machine_cast(&input, T::UInt64, IntegerCastMode::CConversion),
        Some(original),
    );
    assert!(!signed.written_compound_has_native_output());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn execution_cast_keeps_the_registered_word_slot_cold() {
    use crate::kernel::{Address, ExecutionValue, KernelMemoryRead, KernelTermExport, LoadKind};
    use MachineIntegerType as T;

    let _session = crate::kernel::VerificationSession::enter();
    let point = crate::kernel::ExecutionState::new()
        .begin_function_entry_memory()
        .program_point()
        .for_exact_read();
    let address = Address::symbolic(Variable(997_660));
    let kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
    let read = KernelMemoryRead::at(point.clone(), &address).written_read(kind);
    let root = crate::kernel::test_terms::written_slot(
        T::UInt64,
        KernelTerm::from_owned_machine_read(T::UInt64, read.clone()),
    );
    let input = ExecutionValue::Shared(root.clone());
    let exports = KernelTermExport::machine_export_count();
    for (destination, mode, spelling) in [
        (T::UInt32, IntegerCastMode::Modulo, E::UInt32From64),
        (T::Int32, IntegerCastMode::CConversion, E::UInt32From64),
        (T::Int16, IntegerCastMode::ResultConversion, E::Generic),
        (T::Int64, IntegerCastMode::UInt64BitsToInt64, E::Generic),
    ] {
        let result = execution_machine_cast(&input, destination, mode).unwrap();
        assert_eq!(
            result.ty(),
            &KernelType::Program(destination.program_type())
        );
        let KernelTermNode::MachineCast {
            operand, encoding, ..
        } = result.node()
        else {
            panic!("a symbolic cast keeps its written operand");
        };
        assert_eq!(*encoding, spelling);
        assert_eq!(operand, &root);
    }
    let signed = ExecutionValue::Native(ProgramValue::Int64(
        crate::kernel::RetainedInt64::from_read(read.clone()).unwrap(),
    ));
    let widened = execution_machine_cast(&signed, T::UInt64, IntegerCastMode::Modulo).unwrap();
    let KernelTermNode::MachineCast {
        operand,
        encoding: E::UInt64FromInt64,
        ..
    } = widened.node()
    else {
        panic!("a signed read keeps its own producer in the unsigned conversion");
    };
    assert_eq!(operand.ty(), &KernelType::Program(ProgramType::Int64));
    // The signed read is an owned Int64 read: its typed descriptor.
    assert!(matches!(
        operand.integer_read_form(),
        Some(crate::kernel::IntegerReadForm::Descriptor { .. })
    ));
    assert!(operand.owned_integer_read().unwrap().identity() == read.identity());
    assert!(!operand.has_cached_machine_leaf());
    assert!(matches!(
        root.integer_read_form(),
        Some(crate::kernel::IntegerReadForm::Slot(held, output))
            if held.identity() == read.identity() && output.get().is_none()
    ));
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

/// Pin the symbolic cast spelling and literal result for all source and
/// destination pairs through 64 bits.
#[test]
fn execution_cast_builds_the_conversion_table_term() {
    use crate::kernel::{ExecutionValue, KernelTermExport};
    use MachineIntegerType as T;
    let _session = crate::kernel::VerificationSession::enter();
    let formats = [
        T::Int8,
        T::Int16,
        T::Int32,
        T::Int64,
        T::UInt8,
        T::UInt16,
        T::UInt32,
        T::UInt64,
    ];
    let patterns = [
        0u64,
        1,
        0x7f,
        0x80,
        0xff,
        0x7fff,
        0x8000,
        0xffff,
        0x7fff_ffff,
        0x8000_0000,
        0xffff_ffff,
        u64::MAX,
    ];
    let mut index = 997_700;
    for source in formats {
        for destination in formats {
            index += 1;
            let root =
                KernelTerm::variable(KernelType::Program(source.program_type()), Variable(index));
            let exports = KernelTermExport::machine_export_count();
            let retained = execution_machine_cast(
                &ExecutionValue::Shared(root.clone()),
                destination,
                IntegerCastMode::Modulo,
            )
            .unwrap();
            let variable = |format: T| {
                KernelTerm::variable(KernelType::Program(format.program_type()), Variable(index))
            };
            let expected = match (source, destination) {
                (a, b) if a == b => root,
                (T::UInt64, T::Int64) => variable(T::Int64),
                (T::Int64 | T::UInt64, T::Int32 | T::UInt32) => {
                    // A low word always has the unsigned cast spelling.
                    KernelTerm::machine_cast_shared(
                        E::UInt32From64,
                        T::UInt64,
                        T::UInt32,
                        variable(T::UInt64),
                    )
                    .with_machine_observation_type(destination)
                }
                _ => {
                    let encoding = match (source, destination) {
                        (T::Int32, T::Int64) => E::Int64From32,
                        (T::Int32, T::UInt64) => E::UInt64FromInt32,
                        (T::UInt32, T::Int64) => E::Int64FromUInt32,
                        (T::UInt32, T::UInt64) => E::UInt64From32,
                        (T::Int64, T::UInt64) => E::UInt64FromInt64,
                        _ => E::Generic,
                    };
                    KernelTerm::machine_cast_shared(encoding, source, destination, root)
                }
            };
            assert_eq!(
                retained.ty(),
                &KernelType::Program(destination.program_type())
            );
            assert_eq!(retained, expected, "{source:?} to {destination:?}");
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            let width = source.format().bits();
            for bits in patterns {
                let bits = if width >= 64 {
                    bits
                } else {
                    bits & ((1u64 << width) - 1)
                };
                let literal = KernelTerm::machine_word(source, u128::from(bits));
                let folded = crate::kernel::machine_integer::conversion::convert_value(
                    ExecutionValue::Shared(literal.clone()).into_native(),
                    destination,
                );
                let retained = execution_machine_cast(
                    &ExecutionValue::Shared(literal),
                    destination,
                    IntegerCastMode::Modulo,
                )
                .map(|root| ExecutionValue::Shared(root).into_native());
                assert_eq!(retained, folded, "{source:?} {bits:#x} to {destination:?}");
            }
        }
    }
}
