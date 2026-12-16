//! Float-producing numeric conversions. Construction and import/export are
//! structural; the native producer owns constant normalization and obligations.
use super::*;
use crate::kernel::primitives::float_conversion::{
    numeric_float_conversion_name, numeric_float_conversion_types,
};

// TODO(M5-delete): float/arithmetic.rs still schedules native operands in
// KernelTermImport::float. Both import directions recognize the same signature.
fn native_conversion(term: &OldMachineTerm) -> Option<(ProgramType, ProgramType, &OldMachineTerm)> {
    let OldMachineTerm::PureFunctionApplication { name, arguments } = term else {
        return None;
    };
    let [operand] = arguments.as_slice() else {
        return None;
    };
    let (source, target) = numeric_float_conversion_types(name)?;
    Some((source, target, operand))
}

#[derive(Clone, Copy)]
pub(crate) enum FloatConversionOperand<'a> {
    Native(ProgramType, &'a OldMachineTerm),
    Shared(&'a KernelTerm),
}
impl<'a> FloatConversionOperand<'a> {
    pub(crate) fn shared(self) -> Option<&'a KernelTerm> {
        match self {
            Self::Shared(root) => Some(root),
            _ => None,
        }
    }

    pub(crate) fn source_type(self) -> ProgramType {
        match self {
            Self::Native(source, _) => source,
            Self::Shared(root) => match root.ty() {
                KernelType::Program(source) => *source,
                _ => unreachable!("numeric conversion operand"),
            },
        }
    }
    pub(crate) fn native(self) -> Option<&'a OldMachineTerm> {
        match self {
            Self::Native(_, value) => Some(value),
            _ => None,
        }
    }
}

impl<'a> FloatOperandView<'a> {
    pub(crate) fn widened_float32(self) -> Option<Self> {
        self.float_conversion_operand(KernelFloatType::Float32, KernelFloatType::Float64)
    }

    pub(crate) fn narrowed_float64(self) -> Option<Self> {
        self.float_conversion_operand(KernelFloatType::Float64, KernelFloatType::Float32)
    }

    fn float_conversion_operand(
        self,
        source: KernelFloatType,
        target: KernelFloatType,
    ) -> Option<Self> {
        if self.format() != target {
            return None;
        }
        match self.conversion()? {
            FloatConversionOperand::Native(ty, operand) if ty == source.program_type() => {
                Some(Self::Native(source, operand))
            }
            FloatConversionOperand::Shared(root) => {
                Some(Self::from_shared(root)?).filter(|operand| operand.format() == source)
            }
            _ => None,
        }
    }

    /// A retained conversion's C name and source operand.
    pub(crate) fn written_conversion(self) -> Option<(String, &'a KernelTerm)> {
        let Self::Shared(root) = self else {
            return None;
        };
        root.numeric_conversion_parts()
    }

    pub(crate) fn conversion(self) -> Option<FloatConversionOperand<'a>> {
        match self {
            Self::Native(format, term) => {
                let (source, target, operand) = native_conversion(term)?;
                (target == format.program_type())
                    .then_some(FloatConversionOperand::Native(source, operand))
            }
            Self::Shared(root) => match root.node() {
                KernelTermNode::FloatConvert { operand, .. } => {
                    Some(FloatConversionOperand::Shared(operand))
                }
                _ => None,
            },
        }
    }
}

impl KernelTerm {
    /// Both directions use the same C conversion name in exact word keys
    /// and at the explicit output boundary.
    pub(crate) fn numeric_conversion_parts(&self) -> Option<(String, &Self)> {
        let (name, operand) = self.numeric_conversion_call()?;
        Some((name.to_owned(), operand))
    }

    pub(in crate::kernel) fn numeric_conversion_call(&self) -> Option<(&'static str, &Self)> {
        let KernelTermNode::FloatConvert {
            source,
            destination,
            operand,
        } = self.node()
        else {
            return None;
        };
        Some((
            numeric_float_conversion_name(*source, *destination)?,
            operand,
        ))
    }

    pub(crate) fn float_convert(
        target: KernelFloatType,
        source: ProgramType,
        operand: Self,
    ) -> Result<Self, &'static str> {
        Self::numeric_float_convert(target.program_type(), source, operand)
    }

    pub(crate) fn numeric_float_convert(
        target: ProgramType,
        source: ProgramType,
        operand: Self,
    ) -> Result<Self, &'static str> {
        if numeric_float_conversion_name(source, target).is_none()
            || operand.ty() != &KernelType::Program(source)
        {
            return Err("numeric float conversion types");
        }
        Ok(Self::intern(
            KernelType::Program(target),
            KernelTermNode::FloatConvert {
                source,
                destination: target,
                operand,
            },
        ))
    }
}

#[cfg(test)]
pub(super) fn float_conversion_name(source: ProgramType, target: KernelFloatType) -> String {
    numeric_float_conversion_name(source, target.program_type())
        .expect("typed float conversion")
        .to_owned()
}

impl KernelTermImport {
    pub(crate) fn float_to_machine(
        &mut self,
        target: MachineIntegerType,
        term: &OldMachineTerm,
    ) -> Option<KernelTerm> {
        let (source, destination, operand) = native_conversion(term)?;
        MachineIntegerType::from_program_type(destination)?;
        let format = KernelFloatType::from_program_type(source)?;
        let operand = self.float(format, operand);
        Some(
            KernelTerm::numeric_float_convert(destination, source, operand)
                .ok()?
                .with_machine_observation_type(target),
        )
    }
}

impl KernelTermExport {
    #[cfg(test)]
    #[cfg_attr(feature = "omt-census", track_caller)]
    pub(crate) fn float_to_machine(term: &KernelTerm) -> Result<OldMachineTerm, &'static str> {
        let _conversion = crate::omt_census::enter("float_to_machine");
        let (name, operand) = term
            .numeric_conversion_parts()
            .ok_or("float conversion root")?;
        Ok(OldMachineTerm::PureFunctionApplication {
            name,
            arguments: vec![Self::float_machine(operand)?],
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn float_to_machine_conversions_preserve_types_and_invalid_literal_payloads() {
        let _session = crate::kernel::VerificationSession::enter();
        for source in [KernelFloatType::Float32, KernelFloatType::Float64] {
            for target in [
                MachineIntegerType::Int8,
                MachineIntegerType::UInt8,
                MachineIntegerType::Int16,
                MachineIntegerType::UInt16,
                MachineIntegerType::Int32,
                MachineIntegerType::UInt32,
                MachineIntegerType::Int64,
                MachineIntegerType::UInt64,
            ] {
                let literals = match source {
                    KernelFloatType::Float32 => [0x3fc00000, 0x80000000, 0x7f800000, 0x7fc00001],
                    KernelFloatType::Float64 => [
                        0x3ff8000000000000,
                        0x8000000000000000,
                        0x7ff0000000000000,
                        0x7ff8000000000001,
                    ],
                };
                let variable = KernelTerm::variable(
                    KernelType::Program(source.program_type()),
                    Variable(999970),
                );
                for input in std::iter::once(variable)
                    .chain(literals.map(|bits| source.literal_from_bits(bits)))
                {
                    let root = KernelTerm::numeric_float_convert(
                        target.program_type(),
                        source.program_type(),
                        input.clone(),
                    )
                    .unwrap();
                    let KernelTermNode::FloatConvert {
                        source: actual,
                        operand,
                        ..
                    } = root.node()
                    else {
                        panic!("retained float-to-integer conversion");
                    };
                    assert_eq!(*actual, source.program_type());
                    assert_eq!(operand.ty(), &KernelType::Program(source.program_type()));
                    assert_eq!(root.ty(), &KernelType::Program(target.program_type()));
                    assert_eq!(operand, &input);
                    let exports = KernelTermExport::machine_export_count();
                    let (name, argument) = root.numeric_conversion_call().unwrap();
                    let types = numeric_float_conversion_types(name).unwrap();
                    assert_eq!(types, (source.program_type(), target.program_type()));
                    let restored =
                        KernelTerm::numeric_float_convert(types.1, types.0, argument.clone())
                            .unwrap();
                    assert_eq!(restored, root);
                    let observed = root.with_machine_observation_type(MachineIntegerType::UInt64);
                    assert_eq!(observed.numeric_conversion_call(), Some((name, &input)));
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                }
            }
        }
    }

    #[test]
    fn float_to_machine_rebuild_preserves_unrecognized_signatures() {
        use crate::kernel::test_terms::{int32_add, int32_literal, int32_variable, stored};
        let _session = crate::kernel::VerificationSession::enter();
        for (name, target) in [
            ("c_float64_to_int128", MachineIntegerType::Int128),
            ("c_int32_to_int64", MachineIntegerType::Int64),
        ] {
            let input = int32_add(int32_variable(999971), int32_literal(1));
            let root = KernelTerm::rebuilt_machine_word_call(
                target,
                name.into(),
                vec![stored(input.clone()).into()],
            );
            let (actual, slots) = root.node().written_word_slots().unwrap();
            assert_eq!(actual, name);
            let [WrittenWordSlot::Produced(arg)] = slots else {
                panic!("one typed argument")
            };
            assert_eq!(arg.producer_root(), Some(input));
            assert_eq!(root.ty(), &KernelType::Program(target.program_type()));
            assert!(!root.has_cached_machine_leaf());
        }
    }

    #[test]
    fn float_conversions_retain_typed_operands_and_exact_native_structure() {
        let _session = crate::kernel::VerificationSession::enter();
        for source in [
            ProgramType::Int8,
            ProgramType::UInt8,
            ProgramType::Int16,
            ProgramType::UInt16,
            ProgramType::Int32,
            ProgramType::UInt32,
            ProgramType::Int64,
            ProgramType::UInt64,
            ProgramType::Float32,
            ProgramType::Float64,
        ] {
            for target in [KernelFloatType::Float32, KernelFloatType::Float64] {
                if source == target.program_type() {
                    continue;
                }
                let input = KernelTerm::variable(KernelType::Program(source), Variable(999960));
                let root = KernelTerm::float_convert(target, source, input.clone()).unwrap();
                let count = KernelTermExport::machine_export_count();
                let view = FloatOperandView::from_shared(&root)
                    .unwrap()
                    .conversion()
                    .unwrap();
                assert_eq!(view.source_type(), source);
                assert_eq!(root.children().len(), 1);
                assert_eq!(root.children()[0].ty(), &KernelType::Program(source));
                assert_eq!(KernelTermExport::machine_export_count(), count);
                assert_eq!(view.shared(), Some(&input));
                round_trip_float(&root);
            }
        }
        // Structural conversion preserves exact operands, including signaling NaNs.
        for (source, target, literal) in [
            (
                ProgramType::Int32,
                KernelFloatType::Float32,
                KernelTerm::int32_literal(1),
            ),
            (
                ProgramType::Float32,
                KernelFloatType::Float64,
                KernelFloatType::Float32.literal_from_bits(0x7f800123),
            ),
            (
                ProgramType::Float64,
                KernelFloatType::Float32,
                KernelFloatType::Float64.literal_from_bits(0x8000000000000000),
            ),
        ] {
            let root = KernelTerm::float_convert(target, source, literal.clone()).unwrap();
            assert_eq!(root.children(), &[literal]);
            round_trip_float(&root);
        }
    }

    #[test]
    fn float_conversion_recognition_preserves_unknown_and_mismatched_calls() {
        let _session = crate::kernel::VerificationSession::enter();
        for (name, values) in [
            ("ordinary_call", &[1][..]),
            ("c_int128_to_float32", &[1]),
            ("c_bool_to_float32", &[1]),
            ("c_int32_to_float32", &[]),
            ("c_float32_to_float32", &[1]),
            ("c_int32_to_float64", &[1]),
            ("c_int32_to_float32", &[1, 2]),
        ] {
            let arguments = values.iter().map(|&v| {
                WrittenWordSlot::rewritten_argument(KernelTerm::int32_literal(v)).unwrap()
            });
            let root = WrittenWordSlot::untyped_call(name.into(), arguments)
                .numeric_operand(ProgramType::Float32);
            assert!(matches!(root.node(), KernelTermNode::ImportedScalar(_)));
            assert!(FloatOperandView::Shared(&root).conversion().is_none());
            let (actual, slots) = root.node().written_word_slots().unwrap();
            assert_eq!(actual, name);
            assert_eq!(slots.len(), values.len());
            for (slot, &bits) in slots.iter().zip(values) {
                let Some(WrittenMachineLeaf::Literal(carrier, actual)) = slot.written_leaf() else {
                    panic!("expected a literal")
                };
                assert_eq!(
                    (carrier, actual),
                    (MachineIntegerType::Int32, u128::from(bits))
                );
            }
            assert!(!root.has_cached_machine_leaf());
            assert!(!root.node().written_call_has_native_output());
        }
        let operand =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(999961));
        assert!(
            KernelTerm::float_convert(
                KernelFloatType::Float32,
                ProgramType::UInt32,
                operand.clone()
            )
            .is_err()
        );
        assert!(
            KernelTerm::float_convert(KernelFloatType::Float32, ProgramType::Bool, operand)
                .is_err()
        );
    }
}
