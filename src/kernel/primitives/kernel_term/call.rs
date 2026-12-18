//! A call's numeric observation may change after formation. Its callee
//! and declared result are selected exactly once, at the application.
use super::*;
use crate::kernel::{DeclaredResultType, ExecutionLimit, PureFunctionSignature};

impl KernelTerm {
    /// Apply a resolved declaration to value operands. Pointer results also
    /// need a prepared pointer with the declaration's provenance, bounds
    /// and access evidence. Those calls use the pointer producer.
    pub fn call(
        function: &PureFunctionSignature,
        arguments: Vec<Self>,
    ) -> Result<Self, ExecutionLimit> {
        if function.parameters().len() != arguments.len() {
            return Err(ExecutionLimit::PureFunctionArity {
                expected: function.parameters().len(),
                actual: arguments.len(),
            });
        }
        for (index, (parameter, value)) in function.parameters().iter().zip(&arguments).enumerate()
        {
            if !parameter.accepts_operand(value.ty()) {
                return Err(ExecutionLimit::PureFunctionArgumentType(index + 1));
            }
        }
        let name = function.name().to_owned();
        let result = function.result();
        match result {
            KernelType::Bool | KernelType::Program(ProgramType::Bool) => {
                // A Boolean is always observed at its logical type. Its
                // stored byte is formed when materializing a program value.
                Ok(Self::logical_call(KernelType::Bool, name, arguments))
            }
            KernelType::Integer => Ok(Self::charged_call_node(
                KernelType::Integer,
                name,
                arguments,
                DeclaredResultType::declared(KernelType::Integer),
            )),
            KernelType::Program(ty) if MachineIntegerType::from_program_type(*ty).is_some() => {
                Ok(Self::charged_call_node(
                    result.clone(),
                    name,
                    arguments,
                    DeclaredResultType::declared(result.clone()),
                ))
            }
            KernelType::Program(ty) if KernelFloatType::from_program_type(*ty).is_some() => {
                let format = KernelFloatType::from_program_type(*ty).expect("float result");
                Ok(Self::float_call(
                    format,
                    name,
                    arguments.into_iter().map(|arg| (arg, None)).collect(),
                ))
            }
            KernelType::Algebraic(ty) => Ok(Self::algebraic_call(
                ty.clone(),
                name,
                arguments.into_iter().map(|arg| (arg, None)).collect(),
            )),
            KernelType::Program(ty) => Err(ExecutionLimit::UnsupportedPureFunctionResult(*ty)),
            KernelType::ArrayRef(_) | KernelType::Sequence(_) => {
                unreachable!("a pure function requires a value result")
            }
        }
    }

    /// Visit dependencies for the legacy variable and read collectors.
    /// Only those collectors may flatten an unrepresentable choice into its
    /// guard and branches. Identity and rewrites always retain the slots.
    pub(in crate::kernel) fn with_call_dependencies(
        &self,
        collect: impl FnOnce(&[PureFunctionArgument]),
    ) {
        if let Some(application) = self.integer_application() {
            return collect(application.arguments());
        }
        let KernelTermNode::Call { arguments, .. } = self.node() else {
            unreachable!("expected a call")
        };
        let mut dependencies = Vec::new();
        let mut seen = std::collections::HashSet::new();
        let mut pending: Vec<_> = arguments.iter().rev().collect();
        let mut export = KernelTermExport::default();
        while let Some(input) = pending.pop() {
            if !seen.insert(input.id()) {
                continue;
            }
            crate::instrumentation::record_deterministic_work(1);
            // An algebraic call or constructor can itself contain an
            // unselected pointer. Its operands are dependencies too.
            let descriptor = if matches!(input.ty(), KernelType::Algebraic(_)) {
                export.argument(input)
            } else {
                export.retained_call_argument(input)
            };
            if let Ok(descriptor) = descriptor {
                dependencies.push(descriptor);
            } else {
                pending.extend(input.children().iter().rev());
            }
        }
        collect(&dependencies);
    }

    /// Exact rewrites preserve each declared slot, including signedness.
    /// An observation of the result does not alter the parameter types.
    pub(in crate::kernel) fn with_call_arguments(&self, arguments: Vec<Self>) -> Option<Self> {
        let KernelTermNode::Call {
            name,
            arguments: original,
        } = self.node()
        else {
            return None;
        };
        if original.len() != arguments.len()
            || original
                .iter()
                .zip(&arguments)
                .any(|(before, after)| before.ty() != after.ty())
        {
            return None;
        }
        let declared = self.declared_result().clone();
        if declared.get().is_none() && self.ty().machine_integer_type().is_some() {
            // A signed atom key is a projection. Rewriting it cannot
            // promote it to a declared call.
            return Some(Self::signed_atom_key_call(name.clone(), arguments));
        }
        Some(Self::charged_call_node(
            self.ty().clone(),
            name.clone(),
            arguments,
            declared,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_rewritten_call_preserves_its_slots_declaration_and_observation() {
        let _session = crate::kernel::VerificationSession::enter();
        let signed = KernelType::machine_integer(MachineIntegerType::Int32);
        let function =
            PureFunctionSignature::new("pick".into(), vec![signed.clone()], signed.clone())
                .unwrap();
        let input = KernelTerm::int32_literal(1);
        let other = input.with_machine_observation_type(MachineIntegerType::UInt32);
        assert!(KernelTerm::call(&function, vec![]).is_err());
        assert!(KernelTerm::call(&function, vec![input.clone(), input.clone()]).is_err());
        assert!(KernelTerm::call(&function, vec![other.clone()]).is_err());
        let call = KernelTerm::call(&function, vec![input.clone()]).unwrap();
        assert_eq!(call.ty(), &signed);
        let observed = call.with_machine_observation_type(MachineIntegerType::UInt32);
        assert!(observed.with_call_arguments(vec![]).is_none());
        assert!(observed.with_call_arguments(vec![other.clone()]).is_none());
        assert!(
            observed
                .with_call_arguments(vec![input.clone(), input.clone()])
                .is_none()
        );
        let changed = observed
            .with_call_arguments(vec![KernelTerm::int32_literal(2)])
            .unwrap();
        assert_eq!(changed.ty(), other.ty());
        assert_eq!(changed.declared_result().get(), Some(&signed));
        assert_ne!(observed, changed);
        let key = KernelTerm::signed_atom_key_call("pick".into(), vec![input.clone()]);
        assert_ne!(key, call);
        assert!(
            key.with_call_arguments(vec![input])
                .unwrap()
                .declared_result()
                .get()
                .is_none()
        );
    }
}
