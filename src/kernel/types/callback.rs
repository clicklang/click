//! Canonical function signatures keep every declared type, including
//! qualified pointees and the exceptional outcome.
use super::ProgramType;
use crate::kernel::ExceptionalSignature;
use std::fmt;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct CallbackSignature(Option<crate::TypeId<CallbackParts>>);

/// The Boolean on a component qualifies its immediate pointee.
#[derive(Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct CallbackParts {
    pub result: (ProgramType, bool),
    pub parameters: Vec<(ProgramType, bool)>,
    pub exceptional: ExceptionalSignature,
}

impl CallbackSignature {
    pub const UNSPECIFIED: Self = Self(None);

    pub fn new(
        result: (ProgramType, bool),
        parameters: &[(ProgramType, bool)],
        exceptional: ExceptionalSignature,
    ) -> Option<Self> {
        // Source admission is independent of how the signature is keyed.
        // Only object pointers carry pointee qualification.
        let admitted = |(ty, constant): (ProgramType, bool)| {
            if constant && !ty.is_object_pointer() {
                return false;
            }
            match ty {
                ProgramType::Void | ProgramType::Bool => true,
                ProgramType::Int128 | ProgramType::UInt128 => false,
                ProgramType::Pointer(p) => !matches!(
                    p.get(),
                    ProgramType::Slice(_)
                        | ProgramType::Str
                        | ProgramType::Opaque
                        | ProgramType::Function(_)
                        | ProgramType::Parameter(_)
                        | ProgramType::Int128
                        | ProgramType::UInt128
                ),
                _ => ty.is_numeric_scalar(),
            }
        };
        if parameters.len() > 13
            || !admitted(result)
            || !parameters.iter().copied().all(admitted)
            || matches!(exceptional, ExceptionalSignature::Opaque(_))
        {
            return None;
        }
        static SIGNATURES: std::sync::LazyLock<crate::types::TypeTable<CallbackParts>> =
            std::sync::LazyLock::new(crate::types::TypeTable::new);
        Some(Self(Some(SIGNATURES.intern(CallbackParts {
            result,
            parameters: parameters.to_vec(),
            exceptional,
        }))))
    }

    pub fn parts(self) -> Option<&'static CallbackParts> {
        self.0.map(crate::TypeId::value)
    }
}

impl fmt::Display for CallbackSignature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.declaration_spelling())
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
            .iter()
            .copied()
            .map(spell)
            .collect::<Vec<_>>()
            .join(", ");
        let suffix = match parts.exceptional {
            crate::kernel::ExceptionalSignature::None => "",
            crate::kernel::ExceptionalSignature::Int32 => " throwing int32",
            crate::kernel::ExceptionalSignature::Opaque(_) => {
                unreachable!("opaque callbacks are not admitted")
            }
        };
        format!("{result} (*)({parameters}){suffix}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_components_preserve_result_qualifiers_and_exceptional_channel() {
        let result = (ProgramType::Int32.ptr().ptr(), true);
        let parameters = [(ProgramType::Int16, false), (ProgramType::Void.ptr(), true)];
        let ordinary =
            CallbackSignature::new(result, &parameters, ExceptionalSignature::None).unwrap();
        let exceptional =
            CallbackSignature::new(result, &parameters, ExceptionalSignature::Int32).unwrap();
        assert_ne!(ordinary, exceptional);
        assert_eq!(
            exceptional.parts(),
            Some(&CallbackParts {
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
        assert!(
            CallbackSignature::new((ProgramType::Int32, true), &[], ExceptionalSignature::None)
                .is_none()
        );
    }
}
