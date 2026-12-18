//! Scalar interpretation for the pinned C++ target. Clang retains promotions as
//! explicit typed casts; this module does not infer C++ types from syntax.
use super::CppType;
use crate::kernel;
use crate::kernel::{MachineIntegerConstant, MachineIntegerType, ProgramExpression, ProgramType};
use crate::languages::c::syntax::LongRank;
use crate::languages::interface::InterfaceType;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ScalarKind {
    Bool,
    Int8,
    UInt8,
    Int32,
    Int64,
    UInt32,
    UInt64,
    Int128,
    UInt128,
    /// A value of a generic class template's abstract type argument, which
    /// is only copied.
    Parameter(crate::kernel::TypeParameterName),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Scalar {
    pub kind: ScalarKind,
    pub is_const: bool,
}

impl Scalar {
    pub fn of(value: &CppType) -> Option<Self> {
        let (kind, is_const) = match value {
            CppType::Enumeration {
                is_scoped: true,
                is_fixed: true,
                underlying_type,
                is_const,
                ..
            } if matches!(
                underlying_type.as_ref(),
                CppType::Integer {
                    bits: 8,
                    signed: false,
                    is_const: false,
                    ..
                }
            ) =>
            {
                (ScalarKind::UInt8, *is_const)
            }
            CppType::Boolean { bits: 8, is_const } => (ScalarKind::Bool, *is_const),
            CppType::Parameter { name, is_const } => (
                ScalarKind::Parameter(crate::kernel::TypeParameterName::intern(name)),
                *is_const,
            ),
            CppType::Integer {
                bits,
                signed,
                is_const,
                ..
            } => (
                match (*bits, *signed) {
                    (8, true) => ScalarKind::Int8,
                    (8, false) => ScalarKind::UInt8,
                    (32, true) => ScalarKind::Int32,
                    (64, true) => ScalarKind::Int64,
                    (32, false) => ScalarKind::UInt32,
                    (64, false) => ScalarKind::UInt64,
                    (128, true) => ScalarKind::Int128,
                    (128, false) => ScalarKind::UInt128,
                    _ => return None,
                },
                *is_const,
            ),
            _ => return None,
        };
        Some(Self { kind, is_const })
    }

    pub fn mutable_kind(value: &CppType) -> Option<ScalarKind> {
        Self::of(value)
            .filter(|scalar| !scalar.is_const)
            .map(|scalar| scalar.kind)
    }

    pub fn is(value: &CppType, kind: ScalarKind, is_const: bool) -> bool {
        Self::of(value) == Some(Self { kind, is_const })
    }

    /// Clang resolves plain char signedness under the unit's compiler flags.
    pub fn literal_element(value: &CppType) -> Option<ScalarKind> {
        let CppType::Pointer { pointee } = value else {
            return None;
        };
        let CppType::Integer {
            bits: 8,
            signed,
            is_const: true,
            source_aliases,
        } = pointee.as_ref()
        else {
            return None;
        };
        source_aliases.is_empty().then_some(if *signed {
            ScalarKind::Int8
        } else {
            ScalarKind::UInt8
        })
    }

    /// The bounded native object-pointer profile. Enum values share uint8
    /// contracts, but only the authenticated standard byte declaration grants
    /// character alias access. Import validation checks its locked header pin.
    pub fn pointer_element(value: &CppType, allow_const: bool) -> Option<Self> {
        if !matches!(value, CppType::Integer { .. } | CppType::Parameter { .. })
            && !is_standard_byte(value)
        {
            return None;
        }
        Self::of(value).filter(|scalar| {
            (allow_const || !scalar.is_const)
                && matches!(
                    scalar.kind,
                    ScalarKind::Int32
                        | ScalarKind::UInt32
                        | ScalarKind::Int8
                        | ScalarKind::UInt8
                        | ScalarKind::Parameter(_)
                )
        })
    }
}

/// The record a mutable record pointer, `Node*`, points to: its
/// declaration and name. Its kernel value is an address, as a C struct
/// pointer's is.
pub(super) fn record_pointee(value: &CppType) -> Option<(&str, &str)> {
    match value {
        CppType::Pointer { pointee } => match pointee.as_ref() {
            CppType::Record {
                declaration_id,
                name,
                is_const: false,
            } => Some((declaration_id, name)),
            _ => None,
        },
        _ => None,
    }
}

/// Nominal record behind an object address or reference, retaining const.
/// Source admission separately selects which pointer/reference forms it accepts.
pub(super) fn record_referent(value: &CppType) -> Option<(&str, &str, bool)> {
    match value {
        CppType::Pointer { pointee } | CppType::LvalueReference { pointee } => {
            match pointee.as_ref() {
                CppType::Record {
                    declaration_id,
                    name,
                    is_const,
                } => Some((declaration_id, name, *is_const)),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Nominal candidate only: the importer separately authenticates the declaration
/// span against the pinned standard header before any lowering can use it.
pub(super) fn is_standard_byte(value: &CppType) -> bool {
    matches!(value, CppType::Enumeration { declaration_id, name, is_scoped: true,
        is_fixed: true, .. } if declaration_id == "c:@N@std@E@byte" && name == "std::byte")
}

/// Reinterpretation changes only the access type and byte stride. It cannot
/// grant authority, initialize storage or create a typed object from bytes.
pub(super) fn byte_pointer_cast(source: &CppType, target: &CppType) -> bool {
    matches!((source, target), (CppType::Pointer { pointee: source }, CppType::Pointer { pointee: target })
        if Scalar::pointer_element(source, false).is_some() && is_standard_byte(target)
            && Scalar::pointer_element(target, false).is_some())
}

impl ScalarKind {
    pub fn is_integer(self) -> bool {
        !matches!(self, Self::Bool | Self::Parameter(_))
    }

    pub fn is_wide(self) -> bool {
        matches!(self, Self::Int128 | Self::UInt128)
    }

    pub fn kernel_type(self) -> ProgramType {
        match self {
            Self::Bool => ProgramType::Bool,
            Self::Int8 => ProgramType::Int8,
            Self::UInt8 => ProgramType::UInt8,
            Self::Int32 => ProgramType::Int32,
            Self::Int64 => ProgramType::Int64,
            Self::UInt32 => ProgramType::UInt32,
            Self::UInt64 => ProgramType::UInt64,
            Self::Int128 => ProgramType::Int128,
            Self::UInt128 => ProgramType::UInt128,
            Self::Parameter(name) => ProgramType::Parameter(name),
        }
    }

    pub fn proof_type(self) -> InterfaceType {
        match self {
            Self::Bool => InterfaceType::Bool,
            Self::Int8 => InterfaceType::Int8,
            Self::UInt8 => InterfaceType::UInt8,
            Self::Int32 => InterfaceType::Int32,
            Self::Int64 => InterfaceType::Int64(LongRank::Long),
            Self::UInt32 => InterfaceType::UInt32,
            Self::UInt64 => InterfaceType::UInt64(LongRank::Long),
            Self::Int128 => InterfaceType::Int128,
            Self::UInt128 => InterfaceType::UInt128,
            Self::Parameter(name) => InterfaceType::Parameter(name),
        }
    }

    pub fn pointer_kernel_type(self) -> Option<ProgramType> {
        match self {
            Self::Int32 => Some(ProgramType::Int32Pointer),
            Self::UInt32 => Some(ProgramType::UInt32Pointer),
            Self::Int8 => Some(ProgramType::Int8Pointer),
            Self::UInt8 => Some(ProgramType::UInt8Pointer),
            Self::Parameter(name) => Some(ProgramType::PointerTo(
                crate::kernel::Pointee::Parameter(name),
            )),
            _ => None,
        }
    }

    pub fn pointer_proof_type(self) -> Option<InterfaceType> {
        match self {
            Self::Int32 => Some(InterfaceType::Int32Pointer),
            Self::UInt32 => Some(InterfaceType::UInt32Pointer),
            Self::Int8 => Some(InterfaceType::Int8Pointer),
            Self::UInt8 => Some(InterfaceType::UInt8Pointer),
            Self::Parameter(name) => Some(InterfaceType::ParameterPointer(name)),
            _ => None,
        }
    }

    pub fn parse_literal(self, value: &str) -> Option<ScalarLiteral> {
        let ty = MachineIntegerType::from_program_type(self.kernel_type())?;
        let value = MachineIntegerConstant::parse_decimal(ty, value)?;
        Some(ScalarLiteral(value))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ScalarLiteral(MachineIntegerConstant);

impl ScalarLiteral {
    pub fn kernel_expression(self) -> ProgramExpression {
        kernel::program_expression::checked_integer_literal(self.0)
    }
}

/// Clang has already resolved both integer types. C++20 selects modulo
/// conversion explicitly, including the signed observation of a 64-bit word.
pub(super) fn convert(
    value: ProgramExpression,
    source: ScalarKind,
    target: ScalarKind,
) -> ProgramExpression {
    if source == ScalarKind::UInt64 && target == ScalarKind::Int64 {
        kernel::program_expression::uint64_bits_to_int64(value)
    } else if source.is_integer() && target.is_integer() {
        kernel::program_expression::integer_cast_modulo(value, target.kernel_type())
    } else {
        kernel::program_expression::cast(value, target.kernel_type())
    }
}

pub(super) fn same_unqualified_integer_type(left: &CppType, right: &CppType) -> bool {
    matches!(
        (left, right),
        (
            CppType::Integer {
                bits: left_bits,
                signed: left_signed,
                ..
            },
            CppType::Integer {
                bits: right_bits,
                signed: right_signed,
                ..
            }
        ) if left_bits == right_bits && left_signed == right_signed
    )
}

/// Lvalue-to-rvalue conversion removes the object's top-level const only.
/// Pointer pointee qualification and nominal enum identity remain intact.
pub(super) fn scalar_value_type(value: &CppType) -> CppType {
    let mut value = value.clone();
    if let CppType::Integer { is_const, .. }
    | CppType::Enumeration { is_const, .. }
    | CppType::Boolean { is_const, .. }
    | CppType::Parameter { is_const, .. } = &mut value
    {
        *is_const = false;
    }
    value
}

/// A native reference binds an object of its own type, possibly adding const
/// but never removing it.
pub(super) fn reference_binds(object: &CppType, referent: &CppType) -> bool {
    if let (
        CppType::Record {
            declaration_id: source,
            name: source_name,
            is_const: source_const,
        },
        CppType::Record {
            declaration_id: target,
            name: target_name,
            is_const: target_const,
        },
    ) = (object, referent)
    {
        return source == target && source_name == target_name && (!source_const || *target_const);
    }
    same_scalar_type(&scalar_value_type(object), &scalar_value_type(referent))
        && (Scalar::of(referent).is_some_and(|scalar| scalar.is_const)
            || !Scalar::of(object).is_some_and(|scalar| scalar.is_const))
}

/// The element a native reference refers to: an `int`, `unsigned int`,
/// `char`, `unsigned char` or `std::byte`, possibly const.
pub(super) fn reference_element(value: &CppType) -> Option<Scalar> {
    match value {
        CppType::LvalueReference { pointee } => Scalar::pointer_element(pointee, true),
        _ => None,
    }
}

/// A native pointer may add pointee const without changing its element type.
pub(super) fn pointer_qualification(source: &CppType, target: &CppType) -> bool {
    match (source, target) {
        (CppType::Pointer { pointee: source }, CppType::Pointer { pointee: target }) => {
            Scalar::pointer_element(source, true).is_some_and(|element| !element.is_const)
                && Scalar::pointer_element(target, true).is_some_and(|element| element.is_const)
                && same_scalar_type(&scalar_value_type(source), &scalar_value_type(target))
        }
        _ => false,
    }
}

/// Whether this is a void pointer, with the pointee's const qualification.
pub(super) fn void_pointer(value: &CppType) -> Option<bool> {
    match value {
        CppType::Pointer { pointee } => match pointee.as_ref() {
            CppType::Void => Some(false),
            CppType::ConstVoid => Some(true),
            _ => None,
        },
        _ => None,
    }
}

/// Whether a returned reference or pointer refers to a const native element.
pub(super) fn returns_constant_element(value: &CppType) -> bool {
    if let Some(is_const) = void_pointer(value) {
        return is_const;
    }
    match value {
        CppType::LvalueReference { pointee } | CppType::Pointer { pointee } => {
            Scalar::pointer_element(pointee, true).is_some_and(|element| element.is_const)
                || matches!(pointee.as_ref(), CppType::Record { is_const: true, .. })
        }
        _ => false,
    }
}

pub(super) fn same_scalar_type(left: &CppType, right: &CppType) -> bool {
    match (left, right) {
        (CppType::Pointer { pointee: left }, CppType::Pointer { pointee: right })
        | (
            CppType::LvalueReference { pointee: left },
            CppType::LvalueReference { pointee: right },
        ) => same_scalar_type(left, right),
        (
            CppType::Integer {
                bits: left_bits,
                signed: left_signed,
                is_const: left_const,
                ..
            },
            CppType::Integer {
                bits: right_bits,
                signed: right_signed,
                is_const: right_const,
                ..
            },
        ) => left_bits == right_bits && left_signed == right_signed && left_const == right_const,
        (
            CppType::Boolean {
                bits: left_bits,
                is_const: left_const,
            },
            CppType::Boolean {
                bits: right_bits,
                is_const: right_const,
            },
        ) => left_bits == right_bits && left_const == right_const,
        _ => left == right,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pointer_qualification_preserves_native_identity_and_only_adds_const() {
        let pointer = |bits, signed, is_const| CppType::Pointer {
            pointee: Box::new(CppType::Integer {
                bits,
                signed,
                is_const,
                source_aliases: Vec::new(),
            }),
        };
        for (bits, signed) in [(32, true), (32, false), (8, true), (8, false)] {
            let mutable = pointer(bits, signed, false);
            let constant = pointer(bits, signed, true);
            assert!(pointer_qualification(&mutable, &constant));
            assert!(!pointer_qualification(&constant, &mutable));
            assert!(!pointer_qualification(&mutable, &mutable));
            assert!(!pointer_qualification(&constant, &constant));
            for (other_bits, other_signed) in
                [(32, true), (32, false), (8, true), (8, false), (64, true)]
            {
                if (bits, signed) != (other_bits, other_signed) {
                    assert!(!pointer_qualification(
                        &mutable,
                        &pointer(other_bits, other_signed, true)
                    ));
                }
            }
        }
    }

    #[test]
    fn scalar_classification_preserves_qualification_and_rejects_unsupported_widths() {
        for bits in [0, 1, 8, 16, 32, 64, 128] {
            for signed in [false, true] {
                for is_const in [false, true] {
                    let ty = CppType::Integer {
                        bits,
                        signed,
                        is_const,
                        source_aliases: vec![],
                    };
                    let scalar = Scalar::of(&ty);
                    let supported = matches!(bits, 8 | 32 | 64 | 128);
                    assert_eq!(scalar.is_some(), supported);
                    assert_eq!(Scalar::mutable_kind(&ty).is_some(), supported && !is_const);
                    if let Some(scalar) = scalar {
                        assert_eq!(scalar.is_const, is_const);
                        // Qualifiers are preserved independently of value kind.
                        let unqualified = CppType::Integer {
                            bits,
                            signed,
                            is_const: false,
                            source_aliases: vec![],
                        };
                        assert!(same_unqualified_integer_type(&ty, &unqualified));
                        assert_eq!(same_scalar_type(&ty, &unqualified), !is_const);
                        assert!(
                            Scalar::of(&CppType::Pointer {
                                pointee: Box::new(ty)
                            })
                            .is_none()
                        );
                    }
                }
            }
        }
        for bits in [1, 8, 32] {
            assert_eq!(
                Scalar::mutable_kind(&CppType::Boolean {
                    bits,
                    is_const: false
                }),
                (bits == 8).then_some(ScalarKind::Bool)
            );
        }
    }

    #[test]
    fn integer_literals_use_one_checked_interpretation_at_both_boundaries() {
        for (kind, accepted, rejected) in [
            (
                ScalarKind::UInt8,
                vec!["0", "128", "255"],
                vec!["-1", "256"],
            ),
            (
                ScalarKind::Int32,
                vec!["-2147483648", "2147483647", "0"],
                vec!["-2147483649", "2147483648"],
            ),
            (
                ScalarKind::Int64,
                vec!["-9223372036854775808", "9223372036854775807", "0"],
                vec!["-9223372036854775809", "9223372036854775808"],
            ),
            (
                ScalarKind::Int128,
                vec![
                    "-170141183460469231731687303715884105728",
                    "170141183460469231731687303715884105727",
                    "0",
                ],
                vec![
                    "-170141183460469231731687303715884105729",
                    "170141183460469231731687303715884105728",
                ],
            ),
            (
                ScalarKind::UInt128,
                vec![
                    "0",
                    "18446744073709551616",
                    "340282366920938463463374607431768211455",
                ],
                vec!["-1", "340282366920938463463374607431768211456"],
            ),
            (
                ScalarKind::UInt32,
                vec!["0", "4294967295"],
                vec!["-1", "4294967296"],
            ),
            (
                ScalarKind::UInt64,
                vec!["0", "18446744073709551615"],
                vec!["-1", "18446744073709551616"],
            ),
        ] {
            for value in accepted {
                let parsed = kind.parse_literal(value).unwrap();
                // All parsed boundary values produce a typed kernel literal.
                let _ = parsed.kernel_expression();
            }
            for value in rejected.into_iter().chain(["", "1.0", "not-an-integer"]) {
                assert!(kind.parse_literal(value).is_none(), "{kind:?}: {value}");
            }
        }
        assert!(ScalarKind::Bool.parse_literal("1").is_none());
    }

    #[test]
    fn cpp20_constant_conversions_use_modulo_policy_and_preserve_target_type() {
        for (source, literal, target, expected) in [
            (
                ScalarKind::UInt64,
                "18446744073709551615",
                ScalarKind::Int64,
                "-1",
            ),
            (
                ScalarKind::Int64,
                "-9223372036854775808",
                ScalarKind::Int32,
                "0",
            ),
            (
                ScalarKind::Int64,
                "9223372036854775807",
                ScalarKind::Int32,
                "-1",
            ),
            (
                ScalarKind::Int32,
                "-1",
                ScalarKind::UInt64,
                "18446744073709551615",
            ),
            (
                ScalarKind::UInt32,
                "4294967295",
                ScalarKind::Int64,
                "4294967295",
            ),
            (ScalarKind::Int64, "-1", ScalarKind::UInt32, "4294967295"),
            (ScalarKind::UInt32, "4294967295", ScalarKind::Int32, "-1"),
        ] {
            let converted = convert(
                source.parse_literal(literal).unwrap().kernel_expression(),
                source,
                target,
            );
            let actual = kernel::prove_program_expression_evaluation(
                kernel::ExecutionState::new(),
                converted,
            )
            .unwrap();
            let expected = kernel::prove_program_expression_evaluation(
                kernel::ExecutionState::new(),
                target.parse_literal(expected).unwrap().kernel_expression(),
            )
            .unwrap();
            let outcome = |theorem: &kernel::Theorem| {
                let kernel::Proposition::ProgramExpressionEvaluates { outcome, .. } =
                    theorem.proposition()
                else {
                    panic!("expected expression evaluation");
                };
                outcome.clone()
            };
            assert_eq!(outcome(&actual), outcome(&expected));
        }
        // Nonconstant casts retain the checked runtime operation and its
        // language-specific policy; constant folding does not erase operands.
        let variable = crate::kernel::program_expression::variable("wide");
        assert_eq!(
            convert(variable.clone(), ScalarKind::UInt64, ScalarKind::Int64),
            kernel::program_expression::uint64_bits_to_int64(variable)
        );
    }
}
