//! A variadic contract receives a List<VarArg> in call order. A VarArg
//! records the promoted C type alongside its logical package. Resolve all
//! constructors against the library, including the empty list on a call
//! with only fixed arguments.

use super::target::LongRank;
use crate::kernel::{
    AlgebraicValueType, DatatypeDeclarations, ProgramExpression, TypeParameterName,
};
use crate::languages::interface::InterfaceType;

/// The declaration that a parameter spelled `...args` imports.
pub const STDARG_MODULE: &str = "library/c/stdarg.click";

/// Surface provides the declaration environment to the program frontend.
/// The parser needs it only when it sees a variadic call.
pub type Resolver = fn() -> Result<&'static Types, String>;

pub struct Types {
    pub constructors: Constructors,
    declarations: DatatypeDeclarations,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Constructors {
    descriptor: TypeParameterName,
    argument: TypeParameterName,
    pub list: TypeParameterName,
}

/// Prepared before unsequenced-argument checking. `observation` is the
/// Option<T> used by an ordinary typed package match.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Promoted {
    variant: &'static str,
    observation: TypeParameterName,
}

impl Types {
    pub fn resolve(declarations: DatatypeDeclarations) -> Result<Self, String> {
        let descriptor = declarations.instantiate("CArgType", &[])?;
        let argument = declarations.instantiate("VarArg", &[])?;
        let list = declarations.instantiate("List", &[argument.value_type()])?;
        let constructors = Constructors {
            descriptor: TypeParameterName::of(&descriptor),
            argument: TypeParameterName::of(&argument),
            list: TypeParameterName::of(&list),
        };
        Ok(Self {
            constructors,
            declarations,
        })
    }

    /// Project the C type only after selecting its descriptor. In particular
    /// both signed 64-bit ranks have the same logical int64 payload, and
    /// either plain-char ABI uses the library's byte view.
    pub(super) fn promoted(
        &self,
        ty: InterfaceType,
        constant: bool,
    ) -> Result<Option<(InterfaceType, Promoted)>, String> {
        use InterfaceType as C;
        crate::instrumentation::record_deterministic_work(1);
        let (variant, payload) = match ty {
            C::Int32 => ("Int", ty),
            C::UInt32 => ("UInt", ty),
            C::Int64(LongRank::Long) => ("Long", ty),
            C::UInt64(LongRank::Long) => ("ULong", ty),
            C::Int64(LongRank::LongLong) => ("LongLong", ty),
            C::UInt64(LongRank::LongLong) => ("ULongLong", ty),
            C::Pointer(_) if matches!(ty.pointee(), Some(C::Char(_))) => (
                if constant { "ConstCharPtr" } else { "CharPtr" },
                C::UInt8.ptr(),
            ),
            C::Pointer(_) if ty.pointee() == Some(C::Int32) => {
                (if constant { "ConstIntPtr" } else { "IntPtr" }, ty)
            }
            _ => return Ok(None),
        };
        if self
            .constructors
            .descriptor
            .algebraic_type()
            .variant(variant)
            .is_none_or(|v| !v.fields.is_empty())
        {
            return Err(format!("missing library constructor `CArgType::{variant}`"));
        }
        let key = AlgebraicValueType::Program(payload.to_kernel_type());
        let option = self.declarations.instantiate("Option", &[key])?;
        Ok(Some((
            payload,
            Promoted {
                variant,
                observation: TypeParameterName::of(&option),
            },
        )))
    }
}

impl Constructors {
    pub(super) fn arguments_expression(
        self,
        arguments: impl DoubleEndedIterator<Item = (Promoted, ProgramExpression)>,
    ) -> ProgramExpression {
        let construct = |enum_type, variant: &str, fields| ProgramExpression::EnumConstruct {
            enum_type,
            variant: variant.into(),
            fields,
        };
        arguments.rev().fold(
            construct(self.list, "Nil", vec![]),
            |tail, (promoted, value)| {
                crate::instrumentation::record_deterministic_work(1);
                let descriptor = construct(self.descriptor, promoted.variant, vec![]);
                let package = ProgramExpression::Pack {
                    observation: promoted.observation.algebraic_type(),
                    value: Box::new(value),
                };
                let argument = construct(self.argument, "Arg", vec![descriptor, package]);
                construct(self.list, "Cons", vec![argument, tail])
            },
        )
    }
}
