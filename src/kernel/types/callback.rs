//! An exact, inline function-pointer type. The return and each argument
//! carry their own pointee qualification. A leading 1 preserves arity,
//! including signatures whose first types have code zero.
use super::ProgramType;
use crate::kernel::ExceptionalSignature;
use std::fmt;

/// The 14 base-46 digits (return plus up to 13 parameters) and sentinel
/// fit below bit 79. That bit selects the int32 exceptional channel.
#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct CallbackSignature([u8; 10]);

const QUALIFIED: u128 = 23;
const RADIX: u128 = 2 * QUALIFIED;
const EXCEPTION: u128 = 1 << 79;
const MAX_PARAMETERS: usize = 13;

/// A decoded signature. The Boolean on a component qualifies its pointee.
#[derive(Debug, PartialEq, Eq)]
pub struct CallbackParts {
    pub result: (ProgramType, bool),
    pub parameters: Vec<(ProgramType, bool)>,
    pub exceptional: ExceptionalSignature,
}

// These are the established callback codes. Use one table in both directions.
macro_rules! component_codes {
    ($($ty:ident = $code:literal),+ $(,)?) => {
        fn encode((ty, constant): (ProgramType, bool)) -> Option<u128> {
            if constant && !ty.is_object_pointer() {
                return None;
            }
            let code = match ty {
                $(ProgramType::$ty => $code,)+
                _ => return None,
            };
            Some(code + if constant { QUALIFIED } else { 0 })
        }

        fn decode(digit: u128) -> Option<(ProgramType, bool)> {
            let ty = match digit % QUALIFIED {
                $($code => ProgramType::$ty,)+
                _ => return None,
            };
            let constant = digit >= QUALIFIED;
            (!constant || ty.is_object_pointer()).then_some((ty, constant))
        }
    }
}

component_codes! {
    Void = 0, Int32 = 1, UInt8 = 2, UInt32 = 3,
    Int32Pointer = 4, UInt8Pointer = 5, Int32PointerPointer = 6, UInt8PointerPointer = 7,
    Int16 = 8, UInt16 = 9, Int64 = 10, UInt64 = 11,
    Int16Pointer = 12, UInt16Pointer = 13, UInt32Pointer = 14,
    Int64Pointer = 15, UInt64Pointer = 16, Float32 = 17, Float64 = 18,
    Bool = 19, VoidPointer = 20, Int8 = 21, Int8Pointer = 22,
}

impl CallbackSignature {
    pub const UNSPECIFIED: Self = Self([0; 10]);

    /// Form an exact supported signature. The caller decides whether its
    /// boundary admits an unspecified callback.
    pub fn new(
        result: (ProgramType, bool),
        parameters: &[(ProgramType, bool)],
        exceptional: ExceptionalSignature,
    ) -> Option<Self> {
        if parameters.len() > MAX_PARAMETERS {
            return None;
        }
        let mut word = RADIX + encode(result)?;
        for &parameter in parameters {
            word = word * RADIX + encode(parameter)?;
        }
        match exceptional {
            ExceptionalSignature::None => {}
            ExceptionalSignature::Int32 => word |= EXCEPTION,
            ExceptionalSignature::Opaque(_) => return None,
        }
        Some(Self::pack(word))
    }

    fn pack(word: u128) -> Self {
        Self(word.to_le_bytes()[..10].try_into().unwrap())
    }

    fn word(self) -> u128 {
        let mut bytes = [0; 16];
        bytes[..10].copy_from_slice(&self.0);
        u128::from_le_bytes(bytes)
    }

    pub fn parts(self) -> Option<CallbackParts> {
        let mut word = self.word();
        let exceptional = if word & EXCEPTION == 0 {
            ExceptionalSignature::None
        } else {
            word &= !EXCEPTION;
            ExceptionalSignature::Int32
        };
        let mut parameters = Vec::new();
        while word >= RADIX * RADIX {
            if parameters.len() == MAX_PARAMETERS {
                return None;
            }
            parameters.push(decode(word % RADIX)?);
            word /= RADIX;
        }
        if word / RADIX != 1 {
            return None;
        }
        parameters.reverse();
        Some(CallbackParts {
            result: decode(word % RADIX)?,
            parameters,
            exceptional,
        })
    }

    /// Fixtures also need opaque or intentionally malformed encodings.
    #[cfg(any(test, feature = "test-support"))]
    pub fn from_encoded(encoded: u128) -> Self {
        assert!(
            encoded < 1u128 << 80,
            "callback signature capacity exceeded"
        );
        Self::pack(encoded)
    }
}

impl fmt::Display for CallbackSignature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.word(), f)
    }
}

impl fmt::Debug for CallbackSignature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl ProgramType {
    #[cfg(any(test, feature = "test-support"))]
    pub fn function_pointer_signature(result: Self, parameters: &[Self]) -> CallbackSignature {
        Self::qualified_function_pointer_signature(
            result,
            false,
            &parameters.iter().map(|&ty| (ty, false)).collect::<Vec<_>>(),
        )
    }

    pub fn qualified_function_pointer_signature(
        result: Self,
        constant: bool,
        parameters: &[(Self, bool)],
    ) -> CallbackSignature {
        CallbackSignature::new((result, constant), parameters, ExceptionalSignature::None)
            .unwrap_or(CallbackSignature::UNSPECIFIED)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_components_preserve_result_qualifiers_and_exceptional_channel() {
        let result = (ProgramType::Int32PointerPointer, true);
        let parameters = [
            (ProgramType::Int16, false),
            (ProgramType::VoidPointer, true),
        ];
        let ordinary =
            CallbackSignature::new(result, &parameters, ExceptionalSignature::None).unwrap();
        let exceptional =
            CallbackSignature::new(result, &parameters, ExceptionalSignature::Int32).unwrap();
        assert_ne!(ordinary, exceptional);
        assert_eq!(
            exceptional.parts(),
            Some(CallbackParts {
                result,
                parameters: parameters.to_vec(),
                exceptional: ExceptionalSignature::Int32,
            })
        );
        let opaque = crate::kernel::TypeParameterName::intern("callback::exception");
        assert_eq!(
            CallbackSignature::new(result, &parameters, ExceptionalSignature::Opaque(opaque)),
            None
        );
        assert_eq!(CallbackSignature::UNSPECIFIED.parts(), None);
        assert_eq!(CallbackSignature::from_encoded(1).parts(), None);
        assert_eq!(
            CallbackSignature::from_encoded(RADIX + QUALIFIED).parts(),
            None
        );
    }
}

impl CallbackSignature {
    pub fn declaration_spelling(self) -> String {
        let Some(parts) = self.parts() else {
            return "a function pointer of unspecified type".to_string();
        };
        let spell = |(ty, constant): (ProgramType, bool)| {
            let spelling = ty.declaration_spelling();
            if constant {
                format!("const {spelling}")
            } else {
                spelling
            }
        };
        let result = spell(parts.result);
        let parameters = parts
            .parameters
            .into_iter()
            .map(spell)
            .collect::<Vec<_>>()
            .join(", ");
        let suffix = match parts.exceptional {
            crate::kernel::ExceptionalSignature::None => "",
            crate::kernel::ExceptionalSignature::Int32 => " throwing int32",
            crate::kernel::ExceptionalSignature::Opaque(_) => {
                unreachable!("no opaque callback encoding")
            }
        };
        format!("{result} (*)({parameters}){suffix}")
    }
}
