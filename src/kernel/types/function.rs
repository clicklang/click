//! A pure function is selected by its declaration. Its parameters are
//! expression domains, including array references. The declaration is
//! independent of the state, written arguments and any later observation.
//! A C callback is a separate program type.
use super::{
    KernelType, ProgramType,
    intern::{Interned, Key, Pool},
};
use crate::kernel::{PureFunctionArgument, PureFunctionArgumentView, SpecPureFunctionArgument};
use std::sync::{LazyLock, Mutex};

#[derive(Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
struct Signature {
    name: String,
    parameters: Vec<KernelType>,
    result: KernelType,
    // Logical equality omits declared field classes. Interning a callee
    // must retain the exact evidence for every algebraic argument and result.
    schemas: Box<[super::AlgebraicSchemas]>,
}

impl Key for Signature {
    fn pool() -> &'static Mutex<Pool<Self>> {
        static POOL: LazyLock<Mutex<Pool<Signature>>> = LazyLock::new(Mutex::default);
        &POOL
    }
}

/// A monomorphized logical function. The name includes the selected
/// generic instance. Argument and result types retain their own identities.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct PureFunctionSignature(Interned<Signature>);

impl PureFunctionSignature {
    pub fn new(
        name: String,
        parameters: Vec<KernelType>,
        result: KernelType,
    ) -> Result<Self, String> {
        if name.is_empty() {
            return Err("a pure function needs a name".into());
        }
        if matches!(
            result,
            KernelType::ArrayRef(_) | KernelType::Program(ProgramType::Void)
        ) {
            return Err(format!(
                "invalid result type {result:?} of pure function `{name}`"
            ));
        }
        for (i, ty) in parameters.iter().enumerate() {
            let valid = match ty {
                KernelType::Program(ProgramType::Void) => false,
                KernelType::ArrayRef(element) => element.pointer_to().is_some(),
                _ => true,
            };
            if !valid {
                return Err(format!(
                    "invalid type {ty:?} of pure function `{name}` parameter {}",
                    i + 1
                ));
            }
        }
        crate::instrumentation::record_deterministic_work(name.len() + parameters.len());
        let schemas = parameters
            .iter()
            .chain([&result])
            .filter_map(|ty| match ty {
                KernelType::Algebraic(ty) => Some(ty.schemas.clone()),
                _ => None,
            })
            .collect();
        Ok(Self(Interned::new(Signature {
            schemas,
            name,
            parameters,
            result,
        })))
    }

    pub fn name(&self) -> &str {
        &self.0.name
    }

    pub fn parameters(&self) -> &[KernelType] {
        &self.0.parameters
    }

    pub fn result(&self) -> &KernelType {
        &self.0.result
    }

    fn require_arity(&self, actual: usize) -> Result<(), String> {
        let arity = self.parameters().len();
        if actual != arity {
            return Err(format!(
                "pure function `{}` expects {arity} arguments, got {actual}",
                self.name()
            ));
        }
        Ok(())
    }

    /// Bind the source operands once. A program expression can still refer
    /// to a local or a recorded point. Check its selected producer at the
    /// point of use, without trying to evaluate the source during formation.
    pub fn bind(self, arguments: Vec<SpecPureFunctionArgument>) -> Result<SpecPureCall, String> {
        self.bind_arguments(arguments.into_iter().map(Ok))
    }

    /// Check arity before asking the frontend to lower any operand.
    /// The iterator yields each original argument, including excess ones.
    pub fn bind_arguments(
        self,
        written: impl ExactSizeIterator<Item = Result<SpecPureFunctionArgument, String>>,
    ) -> Result<SpecPureCall, String> {
        self.require_arity(written.len())?;
        let mut arguments = Vec::with_capacity(written.len());
        for (i, argument) in written.enumerate() {
            let argument = argument?;
            let expected = &self.parameters()[i];
            crate::instrumentation::record_deterministic_work(1);
            if !expected.accepts_spec_argument(&argument) {
                return Err(format!(
                    "pure function `{}` argument {} expects {expected:?}",
                    self.name(),
                    i + 1
                ));
            }
            arguments.push(argument);
        }
        Ok(SpecPureCall {
            function: self,
            arguments,
        })
    }
}

/// A call retains its selected signature. Rewrites can map the operands
/// but cannot change the callee, append an argument or choose a result.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct SpecPureCall {
    function: PureFunctionSignature,
    arguments: Vec<SpecPureFunctionArgument>,
}

impl SpecPureCall {
    pub fn function(&self) -> &PureFunctionSignature {
        &self.function
    }

    pub fn name(&self) -> &str {
        self.function.name()
    }

    pub fn arguments(&self) -> &[SpecPureFunctionArgument] {
        &self.arguments
    }

    /// Alpha-renaming updates binders inside the same argument slots.
    pub(in crate::kernel) fn rename_arguments(
        &mut self,
        rename: impl FnMut(&mut SpecPureFunctionArgument),
    ) {
        self.arguments.iter_mut().for_each(rename);
    }

    pub(in crate::kernel) fn map(
        &self,
        transform: impl FnMut(&SpecPureFunctionArgument) -> SpecPureFunctionArgument,
    ) -> Self {
        Self {
            function: self.function.clone(),
            arguments: self.arguments.iter().map(transform).collect(),
        }
    }

    pub(in crate::kernel) fn try_map<E>(
        &self,
        transform: impl FnMut(&SpecPureFunctionArgument) -> Result<SpecPureFunctionArgument, E>,
    ) -> Result<Self, E> {
        Ok(Self {
            function: self.function.clone(),
            arguments: self
                .arguments
                .iter()
                .map(transform)
                .collect::<Result<_, _>>()?,
        })
    }
}

impl crate::kernel::SpecExpression {
    /// The result written on this node, when it carries a program type.
    /// A local or a compound expression can depend on its evaluation scope.
    /// Never descend into a child or read path facts for this projection.
    pub fn declared_program_type(&self) -> Option<ProgramType> {
        match self {
            Self::Value(value) => Some(value.program_type()),
            Self::Cast(_, ty)
            | Self::PointerCoercion(_, ty)
            | Self::ResourceField {
                program_type: ty, ..
            }
            | Self::AggregateFieldValue { value_type: ty, .. }
            | Self::MemoryLoad { value_type: ty, .. } => Some(*ty),
            Self::IntegerToMachine { destination, .. } => Some(destination.program_type()),
            Self::PureFunctionApplication { call, .. } => match call.function().result() {
                KernelType::Program(ty) => Some(*ty),
                _ => None,
            },
            _ => None,
        }
    }
}

impl KernelType {
    /// The source has distinct storage and logical Boolean producers.
    /// Passing a truth value to a Bool parameter is the one implicit bridge.
    pub(in crate::kernel) fn accepts_operand(&self, actual: &Self) -> bool {
        self == actual
            || matches!(
                (self, actual),
                (Self::Program(ProgramType::Bool), Self::Bool)
            )
    }

    fn accepts_spec_argument(&self, argument: &SpecPureFunctionArgument) -> bool {
        use SpecPureFunctionArgument as A;
        match (self, argument) {
            (Self::Integer, A::Integer(_)) => true,
            (Self::Algebraic(ty), A::Algebraic(expr)) => ty == &expr.algebraic_type,
            (Self::ArrayRef(element), A::ArrayRef { element_type, .. }) => element_type == element,
            (
                Self::Program(_),
                A::Value(crate::kernel::SpecExpression::PureFunctionApplication { call, .. }),
            ) => self == call.function().result(),
            (Self::Program(ty), A::Value(value)) => value
                .declared_program_type()
                .is_none_or(|actual| *ty == actual),
            (Self::Program(ty), A::ObjectPointer { argument, .. })
                if ty.is_object_pointer() || ty.is_slice_pointer() =>
            {
                self.accepts_spec_argument(argument)
            }
            (Self::ArrayRef(_), A::ObjectPointer { argument, .. }) => {
                self.accepts_spec_argument(argument)
            }
            _ => false,
        }
    }
}

impl PureFunctionArgument {
    /// The immediate argument type without exporting a retained producer.
    pub fn value_type(&self) -> KernelType {
        match self.view() {
            PureFunctionArgumentView::Integer(_) => KernelType::Integer,
            PureFunctionArgumentView::Machine(word) => KernelType::machine_integer(word.ty()),
            PureFunctionArgumentView::Algebraic(value) => match value.root() {
                Some(root) => root.ty().clone(),
                None => KernelType::Algebraic(value.algebraic_type.clone()),
            },
            PureFunctionArgumentView::ArrayRef { element_type, .. } => {
                KernelType::ArrayRef(*element_type)
            }
            PureFunctionArgumentView::Program(value) => KernelType::Program(value.program_type()),
        }
    }
}

#[cfg(any(test, feature = "test-support"))]
impl SpecPureCall {
    /// Fixtures with a default int32 local domain.
    pub fn fixture(
        name: String,
        result: KernelType,
        arguments: Vec<SpecPureFunctionArgument>,
    ) -> Self {
        Self::fixture_with_local(name, result, arguments, ProgramType::Int32)
    }

    /// Helpers building syntax for visitors can include unbound local
    /// expressions. The fixture supplies the domain for those leaves.
    pub fn fixture_with_local(
        name: String,
        result: KernelType,
        arguments: Vec<SpecPureFunctionArgument>,
        local: ProgramType,
    ) -> Self {
        fn ty(argument: &SpecPureFunctionArgument, local: ProgramType) -> KernelType {
            use crate::kernel::SpecPureFunctionArgument as A;
            match argument {
                A::ObjectPointer { argument, .. } => ty(argument, local),
                A::ArrayRef { element_type, .. } => KernelType::ArrayRef(*element_type),
                A::Integer(_) => KernelType::Integer,
                A::Algebraic(value) => KernelType::Algebraic(value.algebraic_type.clone()),
                A::Value(value) => {
                    KernelType::Program(value.declared_program_type().unwrap_or(local))
                }
            }
        }
        let parameters = arguments.iter().map(|arg| ty(arg, local)).collect();
        let function =
            PureFunctionSignature::new(name, parameters, result).expect("test signature");
        Self {
            function,
            arguments,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{
        KernelTerm, SpecExpression, SpecPureFunctionArgument as A, Variable, VerificationSession,
    };

    #[test]
    fn reject_arity_before_lowering_and_wrong_domains_before_evaluation() {
        let _session = VerificationSession::enter();
        let k = KernelType::Program(ProgramType::Int32);
        let f = PureFunctionSignature::new("test".into(), vec![k.clone()], KernelType::Integer)
            .unwrap();
        let never = (0..2).map(|_| panic!("wrong arity must not lower operands"));
        assert!(
            f.clone()
                .bind_arguments(never)
                .unwrap_err()
                .contains("expects 1")
        );
        assert!(f.clone().bind(vec![]).is_err());
        let literal = |ty| {
            A::Value(SpecExpression::value(
                crate::kernel::ExecutionValue::Shared(KernelTerm::variable(ty, Variable(44))),
            ))
        };
        let error = f
            .clone()
            .bind(vec![literal(KernelType::Program(ProgramType::UInt32))])
            .unwrap_err();
        assert!(
            error.contains("argument 1") && error.contains("Int32"),
            "{error}"
        );
        let cast = SpecExpression::Cast(
            Box::new(SpecExpression::value(
                crate::kernel::test_terms::int32_literal_value(1),
            )),
            ProgramType::UInt32,
        );
        assert!(f.clone().bind(vec![A::Value(cast)]).is_err());
        let call = f.clone().bind(vec![literal(k)]).unwrap();
        assert_eq!(call.function(), &f);
        assert_eq!(call.function().result(), &KernelType::Integer);
        assert_eq!(call.arguments().len(), 1);
        let reference = PureFunctionSignature::new(
            "view".into(),
            vec![KernelType::ArrayRef(ProgramType::Int32)],
            KernelType::Integer,
        )
        .unwrap();
        let array = |element_type| A::ArrayRef {
            point: None,
            pointer: SpecExpression::value(crate::kernel::ProgramValue::typed_pointer(
                crate::kernel::Address::null(),
                ProgramType::Int32Pointer,
            )),
            element_type,
        };
        assert!(
            reference
                .clone()
                .bind(vec![array(ProgramType::UInt32)])
                .is_err()
        );
        assert!(reference.bind(vec![array(ProgramType::Int32)]).is_ok());
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/types/function.rs");
}
