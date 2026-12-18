//! Constant numeric conversions shared by evaluation and term rebuilding.
use super::*;

fn integer_to_float_bits(
    negative: bool,
    magnitude: u128,
    fraction_bits: u32,
    exponent_bits: u32,
    bias: i32,
    sign_bit: u64,
) -> u64 {
    let sign = if negative { sign_bit } else { 0 };
    if magnitude == 0 {
        return sign;
    }

    let precision = fraction_bits + 1;
    let highest_bit = 127 - magnitude.leading_zeros();
    let mut exponent = highest_bit as i32;
    let mut significand = if highest_bit < precision - 1 {
        magnitude << (precision - 1 - highest_bit)
    } else {
        crate::kernel::primitives::round_right_to_even(magnitude, highest_bit - (precision - 1))
    };

    if significand == 1u128 << precision {
        significand >>= 1;
        exponent += 1;
    }

    let exponent_limit = (1u32 << exponent_bits) - 1;
    let encoded_exponent = exponent + bias;
    if encoded_exponent >= exponent_limit as i32 {
        return sign | (u64::from(exponent_limit) << fraction_bits);
    }

    sign | ((encoded_exponent as u64) << fraction_bits)
        | ((significand as u64) & ((1u64 << fraction_bits) - 1))
}

pub(in crate::kernel) fn integer_to_float32_bits(negative: bool, magnitude: u128) -> u32 {
    integer_to_float_bits(negative, magnitude, 23, 8, 127, 0x8000_0000) as u32
}

pub(in crate::kernel) fn integer_to_float64_bits(negative: bool, magnitude: u128) -> u64 {
    integer_to_float_bits(negative, magnitude, 52, 11, 1023, 0x8000_0000_0000_0000)
}

pub(in crate::kernel) fn float32_to_float64_bits(bits: u32) -> u64 {
    let sign = u64::from(bits & 0x8000_0000) << 32;
    let exponent = (bits >> 23) & 0xff;
    let fraction = bits & 0x007f_ffff;
    if exponent == 0xff {
        // An infinity widens to an infinity of the same sign. A NaN keeps its
        // payload, which cannot vanish under the shift because a nonzero
        // binary32 fraction stays nonzero in the wider fraction field.
        if fraction == 0 {
            return sign | (0x7ffu64 << 52);
        }
        return sign | (0x7ffu64 << 52) | (u64::from(fraction) << 29);
    }
    if exponent != 0 {
        return sign | (u64::from(exponent + 1023 - 127) << 52) | (u64::from(fraction) << 29);
    }
    if fraction == 0 {
        return sign;
    }

    let highest_bit = 31 - fraction.leading_zeros();
    let unbiased_exponent = highest_bit as i32 - 149;
    let encoded_exponent = (unbiased_exponent + 1023) as u64;
    let significand = fraction ^ (1u32 << highest_bit);
    sign | (encoded_exponent << 52) | (u64::from(significand) << (52 - highest_bit))
}

pub(in crate::kernel) fn float64_to_float32_bits(bits: u64) -> u32 {
    let sign = (bits >> 32) as u32 & 0x8000_0000;
    let exponent = ((bits >> 52) & 0x7ff) as u32;
    let fraction = bits & 0x000f_ffff_ffff_ffff;
    if exponent == 0x7ff {
        return sign
            | if fraction == 0 {
                0x7f80_0000
            } else {
                0x7fc0_0000
            };
    }
    if exponent == 0 && fraction == 0 {
        return sign;
    }

    let (significand, base, highest_bit) = if exponent == 0 {
        let highest_bit = 63 - fraction.leading_zeros();
        (u128::from(fraction), -1074i32, highest_bit)
    } else {
        let significand = (1u128 << 52) | u128::from(fraction);
        let highest_bit = 52;
        (significand, exponent as i32 - 1023 - 52, highest_bit)
    };
    let top_exponent = highest_bit as i32 + base;

    if top_exponent >= -126 {
        let shift = (top_exponent - 23 - base) as u32;
        let mut rounded = crate::kernel::primitives::round_right_to_even(significand, shift);
        let mut exponent = top_exponent;
        if rounded == 1u128 << 24 {
            rounded >>= 1;
            exponent += 1;
        }
        if exponent > 127 {
            return sign | 0x7f80_0000;
        }
        return sign | (((exponent + 127) as u32) << 23) | ((rounded as u32) & 0x007f_ffff);
    }

    let shift = (-149 - base) as u32;
    let rounded = crate::kernel::primitives::round_right_to_even(significand, shift);
    if rounded >= 1u128 << 23 {
        sign | 0x0080_0000
    } else {
        sign | rounded as u32
    }
}

pub(in crate::kernel) fn integer_constant_as_sign_magnitude(
    value: &ProgramValue,
) -> Option<(bool, u128)> {
    match value.numeric_value() {
        ProgramValue::PointerInteger(_) => unreachable!("numeric projection"),
        ProgramValue::Bool(bits) => {
            Some((false, u128::from(bits.operand_view().word32_constant()?)))
        }
        narrow @ (ProgramValue::Int8(_)
        | ProgramValue::UInt8(_)
        | ProgramValue::Int16(_)
        | ProgramValue::UInt16(_)) => {
            let value = MachineIntegerType::from_program_type(narrow.program_type())?
                .constant_from_value(narrow)?
                .to_i128()?;
            Some((value < 0, value.unsigned_abs()))
        }
        ProgramValue::Int32(bits) => {
            let value = MachineOperandView::Shared(bits.operand_root()).word32_constant()? as i32;
            Some((value < 0, u128::from(value.unsigned_abs())))
        }
        ProgramValue::UInt32(bits) => Some((
            false,
            u128::from(MachineOperandView::Shared(bits.operand_root()).word32_constant()?),
        )),
        ProgramValue::Int64(bits) => {
            let value = MachineOperandView::Shared(bits.operand_root()).int64_constant()?;
            Some((value < 0, u128::from(value.unsigned_abs())))
        }
        value @ ProgramValue::UInt64(_) => {
            let (_, operand) = value.written_integer_operand()?;
            Some((false, u128::from(operand.written_unsigned64_constant()?)))
        }
        ProgramValue::Int128(_)
        | ProgramValue::UInt128(_)
        | ProgramValue::Void
        | ProgramValue::Float32(_)
        | ProgramValue::Float64(_)
        | ProgramValue::Pointer(_)
        | ProgramValue::Parameter(_) => None,
    }
}

fn float_significand_as_integer(
    negative: bool,
    exponent: u32,
    fraction: u64,
    fraction_bits: u32,
    exponent_bits: u32,
    bias: i32,
) -> Option<(bool, u128)> {
    let exponent_limit = (1u32 << exponent_bits) - 1;
    if exponent == exponent_limit {
        return None;
    }
    let (significand, base) = if exponent == 0 {
        (u128::from(fraction), 1 - bias - fraction_bits as i32)
    } else {
        (
            (1u128 << fraction_bits) | u128::from(fraction),
            exponent as i32 - bias - fraction_bits as i32,
        )
    };
    let magnitude = if base >= 0 {
        // `checked_shl` only rejects a shift count of 128 or more; it drops
        // any bits carried off the top, which would turn a value too large
        // for the container into a small in-range magnitude. A value that
        // does not fit has no integer conversion at all, which is the same
        // answer the range check below gives for a merely out-of-range one.
        let shift = base as u32;
        if shift >= 128 || significand.leading_zeros() < shift {
            return None;
        }
        significand << shift
    } else if (-base) >= 128 {
        0
    } else {
        significand >> (-base as u32)
    };
    Some((negative && magnitude != 0, magnitude))
}

/// Truncate toward zero and check the destination before constructing
/// either a retained literal or a program value. A refused cast stays symbolic.
fn float_to_integer_constant(
    format: KernelFloatType,
    bits: u64,
    target: MachineIntegerType,
) -> Option<MachineIntegerConstant> {
    if target.bits() > 64 {
        return None;
    }
    let (negative, magnitude) = match format {
        KernelFloatType::Float32 => float_significand_as_integer(
            bits & 0x8000_0000 != 0,
            (bits as u32 >> 23) & 0xff,
            bits & 0x007f_ffff,
            23,
            8,
            127,
        )?,
        KernelFloatType::Float64 => float_significand_as_integer(
            bits >> 63 != 0,
            ((bits >> 52) & 0x7ff) as u32,
            bits & 0x000f_ffff_ffff_ffff,
            52,
            11,
            1023,
        )?,
    };
    if negative {
        MachineIntegerConstant::from_signed(target, -i128::try_from(magnitude).ok()?)
    } else {
        MachineIntegerConstant::from_unsigned(target, magnitude)
    }
}

pub(in crate::kernel) fn float32_to_integer_value(
    bits: u32,
    target_type: ProgramType,
) -> Option<ProgramValue> {
    let target = MachineIntegerType::from_program_type(target_type)?;
    target.constant_value(float_to_integer_constant(
        KernelFloatType::Float32,
        u64::from(bits),
        target,
    )?)
}

pub(in crate::kernel) fn float64_to_integer_value(
    bits: u64,
    target_type: ProgramType,
) -> Option<ProgramValue> {
    let target = MachineIntegerType::from_program_type(target_type)?;
    target.constant_value(float_to_integer_constant(
        KernelFloatType::Float64,
        bits,
        target,
    )?)
}

// Use the same spellings in both directions. A reader of an observed
// conversion can borrow its call name without constructing a call tree.
macro_rules! conversion_formats {
    ($($integer:ident => $name:literal),+ $(,)?) => {
        fn conversion_type(name: &str) -> Option<ProgramType> {
            Some(match name {
                $($name => ProgramType::$integer,)+
                "float32" => ProgramType::Float32,
                "float64" => ProgramType::Float64,
                _ => return None,
            })
        }

        pub(in crate::kernel) fn numeric_float_conversion_name(source: ProgramType, target: ProgramType) -> Option<&'static str> {
            use ProgramType as P;
            Some(match (source, target) {
                $(
                    (P::$integer, P::Float32) => concat!("c_", $name, "_to_float32"),
                    (P::$integer, P::Float64) => concat!("c_", $name, "_to_float64"),
                    (P::Float32, P::$integer) => concat!("c_float32_to_", $name),
                    (P::Float64, P::$integer) => concat!("c_float64_to_", $name),
                )+
                (P::Float32, P::Float64) => "c_float32_to_float64",
                (P::Float64, P::Float32) => "c_float64_to_float32",
                _ => return None,
            })
        }
    };
}

conversion_formats! {
    Int8 => "int8", UInt8 => "uint8", Int16 => "int16", UInt16 => "uint16",
    Int32 => "int32", UInt32 => "uint32", Int64 => "int64", UInt64 => "uint64",
}

pub(crate) fn numeric_float_conversion_types(name: &str) -> Option<(ProgramType, ProgramType)> {
    if name.len() > "c_float64_to_float64".len() {
        return None;
    }
    let (source, target) = name.strip_prefix("c_")?.split_once("_to_")?;
    let source = conversion_type(source)?;
    let target = conversion_type(target)?;
    numeric_float_conversion_name(source, target)?;
    Some((source, target))
}

/// An unsized conversion names its source format in the callee. Read
/// only a literal payload. The enclosing call's result width has no bearing
/// on the argument, including the bit pattern of a floating literal.
pub(in crate::kernel) fn folded_word_conversion(
    name: &str,
    carrier: MachineIntegerType,
    bits: u128,
) -> Option<(MachineIntegerType, u128)> {
    let (source, target) = numeric_float_conversion_types(name)?;
    let operand = if let Some(float) = KernelFloatType::from_program_type(source) {
        float.written_literal(carrier, bits)
    } else {
        let format = MachineIntegerType::from_program_type(source)?;
        // A promoted 8- or 16-bit value and either spelling of a 32-bit
        // value can arrive as a 32-bit word. Wider carriers are distinct.
        if carrier != format && !(carrier.bits() == 32 && format.bits() <= 32) {
            return None;
        }
        KernelTerm::machine_word(format, bits)
    };
    let result = folded_numeric_conversion(source, target, &operand)?;
    match result.node() {
        KernelTermNode::FloatLiteral { carrier, bits } => Some((*carrier, *bits)),
        _ => MachineOperandView::Shared(&result).written_literal_bits(),
    }
}

/// Return the folded machine word of a retained conversion call. Symbols,
/// unrecognized signatures and undefined conversions keep the call.
pub(in crate::kernel) fn fold_literal_conversion_root(
    name: &str,
    operand: &KernelTerm,
) -> Option<KernelTerm> {
    let (carrier, bits) = operand.machine_literal()?.written_bits();
    let (format, bits) = folded_word_conversion(name, carrier, bits)?;
    Some(KernelTerm::machine_word(format, bits))
}

impl KernelTerm {
    /// Fold defined literal conversions while constructing a C numeric
    /// conversion. Symbolic inputs and undefined constants retain the node.
    pub(in crate::kernel) fn numeric_conversion_folded(
        source: ProgramType,
        target: ProgramType,
        operand: KernelTerm,
    ) -> Result<KernelTerm, &'static str> {
        if let Some(folded) = folded_numeric_conversion(source, target, &operand) {
            return Ok(folded);
        }
        Self::numeric_float_convert(target, source, operand)
    }
}

fn folded_numeric_conversion(
    source: ProgramType,
    target: ProgramType,
    operand: &KernelTerm,
) -> Option<KernelTerm> {
    use crate::kernel::KernelFloatType::{Float32, Float64};
    use ProgramType as T;
    if operand.ty() != &KernelType::Program(source) {
        return None;
    }
    let float_bits = || {
        let KernelTermNode::FloatLiteral { .. } = operand.node() else {
            return None;
        };
        FloatOperandView::Shared(operand).literal_bits()
    };
    match (source, target) {
        (T::Float32, T::Float64) => {
            Some(Float64.literal_from_bits(float32_to_float64_bits(float_bits()? as u32)))
        }
        (T::Float64, T::Float32) => {
            Some(Float32.literal_from_bits(u64::from(float64_to_float32_bits(float_bits()?))))
        }
        (source, T::Float32 | T::Float64) => {
            let format = MachineIntegerType::from_program_type(source)?;
            if format.bits() > 64 {
                return None;
            }
            let value = MachineOperandView::Shared(operand)
                .written_literal()?
                .constant_at(format)?
                .to_i128()?;
            let (negative, magnitude) = (value < 0, value.unsigned_abs());
            Some(if target == T::Float32 {
                Float32.literal_from_bits(u64::from(integer_to_float32_bits(negative, magnitude)))
            } else {
                Float64.literal_from_bits(integer_to_float64_bits(negative, magnitude))
            })
        }
        (T::Float32 | T::Float64, target) => {
            let target = MachineIntegerType::from_program_type(target)?;
            let constant = float_to_integer_constant(
                KernelFloatType::from_program_type(source)?,
                float_bits()?,
                target,
            )?;
            Some(KernelTerm::machine_word(target, constant.bits()))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numeric_conversion_names_reverse_exactly_the_supported_float_pairs() {
        use ProgramType as P;
        let types = [
            P::Int8,
            P::UInt8,
            P::Int16,
            P::UInt16,
            P::Int32,
            P::UInt32,
            P::Int64,
            P::UInt64,
            P::Int128,
            P::UInt128,
            P::Bool,
            P::Float32,
            P::Float64,
        ];
        let mut admitted = 0;
        for source in types {
            for target in types {
                let name = format!(
                    "c_{}_to_{}",
                    crate::kernel::program_type_spelling(source),
                    crate::kernel::program_type_spelling(target)
                );
                let written = numeric_float_conversion_name(source, target);
                let expected = source != target
                    && ![source, target]
                        .iter()
                        .any(|&ty| matches!(ty, P::Bool | P::Int128 | P::UInt128))
                    && [source, target]
                        .iter()
                        .any(|&ty| matches!(ty, P::Float32 | P::Float64));
                assert_eq!(written, expected.then_some(name.as_str()));
                assert_eq!(
                    numeric_float_conversion_types(&name),
                    expected.then_some((source, target))
                );
                admitted += usize::from(expected);
            }
        }
        assert_eq!(admitted, 34);
    }

    #[test]
    fn unsized_conversion_literals_use_the_source_carrier() {
        use MachineIntegerType::*;
        let _session = crate::kernel::VerificationSession::enter();
        let exports = KernelTermExport::machine_export_count();
        for (name, input, bits, expected) in [
            (
                "c_int8_to_float32",
                Int32,
                0xffff_ffff,
                Some((Int32, 0xbf80_0000)),
            ),
            (
                "c_uint16_to_float32",
                UInt16,
                0xffff,
                Some((Int32, 0x477f_ff00)),
            ),
            (
                "c_uint32_to_float64",
                Int32,
                0xffff_ffff,
                Some((UInt64, 0x41ef_ffff_ffe0_0000)),
            ),
            (
                "c_float32_to_int16",
                UInt32,
                0xbfc0_0000,
                Some((Int16, 0xffff)),
            ),
            (
                "c_float64_to_float32",
                UInt64,
                0x8000_0000_0000_0000,
                Some((Int32, 0x8000_0000)),
            ),
            ("c_float64_to_int32", Int64, 0x4000_0000_0000_0000, None),
            ("c_uint64_to_float32", Int64, 0, None),
            ("c_float32_to_uint16", Int32, 0x7fc0_0001, None),
            ("c_float32_to_uint8", UInt32, 0x4380_0000, None),
        ] {
            let operand = KernelTerm::written_machine_literal(input, bits);
            let result = fold_literal_conversion_root(name, &operand);
            assert_eq!(
                result,
                expected.map(|(format, bits)| KernelTerm::machine_word(format, bits)),
                "{name}"
            );
            assert!(!operand.has_cached_machine_leaf());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn undefined_conversions_preserve_the_source_bits_and_destination() {
        use ProgramType as P;
        let _session = crate::kernel::VerificationSession::enter();
        let exports = KernelTermExport::machine_export_count();
        for (format, bits, target) in [
            (KernelFloatType::Float32, 0x7fc00001, P::Int32),
            (KernelFloatType::Float64, 0xbff0000000000000, P::UInt64),
            (KernelFloatType::Float64, 0x7ff0000000000000, P::Int64),
        ] {
            let operand = format.literal_from_bits(bits);
            let result = KernelTerm::numeric_conversion_folded(
                format.program_type(),
                target,
                operand.clone(),
            )
            .unwrap();
            let KernelTermNode::FloatConvert {
                source,
                destination,
                operand: input,
            } = result.node()
            else {
                panic!("undefined conversion must remain symbolic")
            };
            assert_eq!(
                (*source, *destination, input),
                (format.program_type(), target, &operand)
            );
            assert!(!operand.has_cached_machine_leaf());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn conversion_rebuild_uses_existing_exact_bits_and_truncation() {
        use ProgramType as P;
        let _session = crate::kernel::VerificationSession::enter();
        let exports = KernelTermExport::machine_export_count();
        for (source, target, input, output) in [
            (P::Int32, P::Float32, 16_777_217, 0x4b800000),
            (P::Float32, P::Float64, 0x80000000, 0x8000000000000000),
            (P::Float32, P::Float64, 0x7f800123, 0x7ff0002460000000),
            (P::Float64, P::Float32, 0xfff8000000000123, 0xffc00000),
            (P::Float32, P::Int32, 0xbff00000, u64::from(u32::MAX)),
            (P::Float64, P::UInt64, 0x3ffc000000000000, 1),
        ] {
            let literal = |ty, bits| match KernelFloatType::from_program_type(ty) {
                Some(format) => format.literal_from_bits(bits),
                None => KernelTerm::machine_word(
                    MachineIntegerType::from_program_type(ty).unwrap(),
                    u128::from(bits),
                ),
            };
            let root = literal(source, input);
            let result =
                KernelTerm::numeric_conversion_folded(source, target, root.clone()).unwrap();
            assert_eq!(result, literal(target, output));
            assert!(!root.has_cached_machine_leaf());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn invalid_float_casts_retain_the_operand_for_obligations() {
        let _session = crate::kernel::VerificationSession::enter();
        for (bits, target) in [
            (0x7ff8_0000_0000_0001, ProgramType::Int32),
            (0x7ff0_0000_0000_0000, ProgramType::UInt64),
            (0xbff0_0000_0000_0000, ProgramType::UInt32),
            (0x43f0_0000_0000_0000, ProgramType::UInt64),
            (0x43e0_0000_0000_0000, ProgramType::Int64),
            (0x47f0_0000_0000_0000, ProgramType::Int8),
        ] {
            let input = KernelFloatType::Float64.literal_from_bits(bits);
            let result =
                KernelTerm::numeric_conversion_folded(ProgramType::Float64, target, input.clone())
                    .unwrap();
            assert!(
                matches!(result.node(), KernelTermNode::FloatConvert {operand, ..} if operand == &input)
            );
            assert!(!input.has_cached_machine_leaf());
        }
    }
}
