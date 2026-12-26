//! The kernel's model of a thread runtime: thread creation and join, shared
//! mutexes, and one-shot atomic publication. A front end binds its library's
//! function names to these operations ([`ThreadRuntimeBinding`]); the kernel
//! decides from the operation, never from a library's names.

use super::{
    DependentTransfer, FunctionContractInterface, InstanceId, ProgramType, ResourceBinderIds,
};
use std::collections::BTreeMap;
use std::sync::Arc;

/// The storage a modeled mutex object occupies. A binding's mutex type must
/// have this size and alignment; the front end checks its declaration.
pub const MUTEX_STORAGE_BYTES: u32 = 40;
pub const MUTEX_STORAGE_ALIGNMENT: u32 = 8;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum MutexOperation {
    Init,
    Lock,
    Unlock,
    Destroy,
}

impl MutexOperation {
    pub const ALL: [Self; 4] = [Self::Init, Self::Lock, Self::Unlock, Self::Destroy];
}

/// Publication has one type binder. Thread declarations use the rest of
/// the runtime namespace, in declaration order, independent of user files.
pub fn publication_payload() -> InstanceId {
    ResourceBinderIds::runtime().instance()
}

pub fn runtime_binder_ids() -> ResourceBinderIds {
    let mut ids = ResourceBinderIds::runtime();
    ids.instance();
    ids
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum ThreadOperation {
    Create,
    Join,
    Mutex(MutexOperation),
}

impl ThreadOperation {
    pub fn all() -> impl Iterator<Item = Self> {
        [Self::Create, Self::Join]
            .into_iter()
            .chain(MutexOperation::ALL.map(Self::Mutex))
    }
}

/// The one-shot publication subset: initialize a flag, release-store it,
/// acquire-load it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PublicationOperation {
    Init,
    Store,
    Load,
}

impl PublicationOperation {
    /// The number of call arguments the modeled operation takes.
    pub(crate) const fn arity(self) -> usize {
        match self {
            Self::Store => 3,
            Self::Init | Self::Load => 2,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RuntimeOperation {
    Thread(ThreadOperation),
    Publication(PublicationOperation),
}

/// A front end's binding of its thread library to the kernel's runtime
/// operations: the function name each operation is called by, and an
/// identity that changes whenever the binding or its trusted specification
/// does.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ThreadRuntimeBinding {
    names: Arc<[(String, RuntimeOperation)]>,
    contracts: Arc<BTreeMap<String, FunctionContractInterface>>,
    identity: String,
}

impl ThreadRuntimeBinding {
    pub fn new(
        names: impl IntoIterator<Item = (String, RuntimeOperation)>,
        identity: String,
    ) -> Self {
        Self {
            names: names.into_iter().collect(),
            contracts: Default::default(),
            identity,
        }
    }

    /// Attach the library's declaration to the selected trusted transition.
    /// It cannot also be applied as an opaque extern contract. Only the
    /// transition may create acquisition and initialization identities.
    pub fn declare(
        &mut self,
        name: &str,
        mut interface: FunctionContractInterface,
        transfers: Vec<DependentTransfer>,
    ) -> Result<(), &'static str> {
        let operation = self
            .thread_operation(name)
            .ok_or("unknown runtime declaration")?;
        let arity = match operation {
            ThreadOperation::Create => 4,
            ThreadOperation::Join | ThreadOperation::Mutex(MutexOperation::Init) => 2,
            ThreadOperation::Mutex(_) => 1,
        };
        if interface.parameters().len() != arity || interface.return_type() != ProgramType::Int32 {
            return Err("runtime declaration has an incompatible signature");
        }
        if self.contracts.contains_key(name) {
            return Err("duplicate runtime declaration");
        }
        interface.opaque_contract_supported = false;
        interface.dependent_transfers = transfers.into();
        link(operation, &interface)?;
        Arc::make_mut(&mut self.contracts).insert(name.into(), interface);
        Ok(())
    }

    pub fn interface(&self, name: &str) -> Option<&FunctionContractInterface> {
        self.contracts.get(name)
    }

    /// The callback position comes from the linked invocation. A caller
    /// uses this for dependency selection and direct-worker restrictions.
    pub fn worker_parameter(&self, name: &str) -> Option<usize> {
        let [transfer] = self.interface(name)?.dependent_transfers() else {
            return None;
        };
        match transfer.source {
            super::TransferSource::Suspend {
                worker: super::DeferredWorker::Parameter(index),
                ..
            } => Some(index),
            _ => None,
        }
    }

    pub fn null_parameter(&self, name: &str) -> Option<usize> {
        let contract = self.interface(name)?;
        let [requirement] = contract.contract_requires() else {
            return None;
        };
        contract
            .parameters()
            .iter()
            .position(|p| equals_zero(requirement, p.binding_name()))
    }

    /// The operation a call to `name` performs, if this binding names it.
    pub fn operation(&self, name: &str) -> Option<RuntimeOperation> {
        self.names
            .iter()
            .find(|(bound, _)| bound == name)
            .map(|(_, operation)| *operation)
    }

    pub fn thread_operation(&self, name: &str) -> Option<ThreadOperation> {
        match self.operation(name)? {
            RuntimeOperation::Thread(operation) => Some(operation),
            RuntimeOperation::Publication(_) => None,
        }
    }

    pub fn publication_operation(&self, name: &str) -> Option<PublicationOperation> {
        match self.operation(name)? {
            RuntimeOperation::Publication(operation) => Some(operation),
            RuntimeOperation::Thread(_) => None,
        }
    }

    pub fn identity(&self) -> &str {
        &self.identity
    }
}

/// Link the clauses to the synchronization rule once. Only the selected
/// permission supplies the associated type. The runtime supports a null
/// option argument and a zero status (except for the two outcomes of create).
/// Refuse a declaration whose public contract would disagree with that rule.
fn link(
    operation: ThreadOperation,
    interface: &FunctionContractInterface,
) -> Result<(), &'static str> {
    use super::mutexes::helper_contracts::{HelperEffect, classify};
    use super::{
        ResourceFamily, ResourceTerm,
        ResourceTransferRole::{Consume, Produce},
        TransferSource,
    };
    use MutexOperation::{Destroy, Init, Lock, Unlock};
    let parameters = interface.parameters();
    let required = interface.contract_requires();
    let ensures = interface.contract_ensures();
    let has_option = matches!(
        operation,
        ThreadOperation::Create | ThreadOperation::Join | ThreadOperation::Mutex(Init)
    );
    let valid_options = match required {
        [] => !has_option,
        [condition] => has_option && equals_zero(condition, parameters[1].binding_name()),
        _ => false,
    };
    if !valid_options {
        return Err("runtime option clauses must require exactly the null option argument");
    }
    let valid_status = match ensures {
        [] => operation == ThreadOperation::Create,
        [condition] => {
            operation != ThreadOperation::Create && equals_zero(condition, &super::CONTRACT_RESULT)
        }
        _ => false,
    };
    if !valid_status {
        return Err("incompatible runtime return status");
    }
    let ThreadOperation::Mutex(op) = operation else {
        use super::DeferredWorker;
        let [right] = interface.dependent_transfers() else {
            return Err("a deferred call needs exactly one completion transfer");
        };
        if right.identity.authority().is_none()
            || right.optional
            || !interface.resource_requires().is_empty()
            || !interface.resource_ensures().is_empty()
            || !matches!(
                (operation, right.role, &right.source),
                (
                    ThreadOperation::Create,
                    Produce,
                    TransferSource::Suspend {
                        slot: 0,
                        worker: DeferredWorker::Parameter(2),
                        argument: 3,
                    }
                ) | (
                    ThreadOperation::Join,
                    Consume,
                    TransferSource::Completion { handle: 0 }
                )
            )
        {
            return Err("the declared completion must refer to this invocation and handle");
        }
        return Ok(());
    };
    let [state] = interface.dependent_transfers() else {
        return Err("a mutex operation must declare exactly one protected state transfer");
    };
    let first = parameters[0].binding_name();
    for spec in interface
        .resource_requires()
        .iter()
        .chain(interface.resource_ensures())
    {
        if spec.is_view() || spec.guard().is_some() || spec.binding_identity().is_none() {
            return Err("runtime requires named, unconditional owned clauses");
        }
        let address = match spec.term() {
            ResourceTerm::MutexUse {
                mutex,
                protected: None,
                ..
            }
            | ResourceTerm::MutexLive { mutex, .. }
            | ResourceTerm::MutexGuard { mutex, .. } => mutex.as_ref(),
            ResourceTerm::Memory(segment) => {
                if segment.start != super::program_expression::int32_literal(0)
                    || !matches!(&segment.end, super::ProgramExpression::Value(value)
                          if value.value().written_machine().and_then(|(_, w)| w.word32_constant())
                              .and_then(|n| n.checked_mul(segment.element_width())) == Some(MUTEX_STORAGE_BYTES))
                {
                    return Err("mutex storage must cover exactly one complete object");
                }
                &segment.base
            }
            _ => return Err("unsupported resource in runtime mutex contract"),
        };
        if !matches!(address, super::ProgramExpression::Variable(id) if id == first) {
            return Err("runtime clauses must describe the selected object");
        }
    }
    let incompatible = "resource transfers are incompatible with the synchronization rule";
    match op {
        Lock | Unlock => {
            let helper = classify(interface)?.ok_or(incompatible)?;
            if (helper.effect == HelperEffect::Acquire) != (op == Lock)
                || interface.resource_requires().len() + interface.resource_ensures().len() != 3
                || state.role != helper.guard.role()
                || state.optional
                || state.source
                    != TransferSource::Payload(
                        helper.access.binding_identity().ok_or(incompatible)?,
                    )
            {
                return Err(incompatible);
            }
        }
        Init | Destroy => {
            let ([input], [output]) = (interface.resource_requires(), interface.resource_ensures())
            else {
                return Err(incompatible);
            };
            let (storage, lifetime) = if op == Init {
                (input, output)
            } else {
                (output, input)
            };
            let source = if op == Init {
                TransferSource::Supplied
            } else {
                TransferSource::Payload(lifetime.binding_identity().ok_or(incompatible)?)
            };
            if storage.family() != ResourceFamily::Memory
                || lifetime.family() != ResourceFamily::MutexLive
                || input.role() != Consume
                || output.role() != Produce
                || state.role != storage.role()
                || state.source != source
                || !state.optional
            {
                return Err(incompatible);
            }
        }
    }
    Ok(())
}

fn equals_zero(clause: &super::SpecProposition, name: &super::BindingName) -> bool {
    use super::{ComparisonOperator, ProgramExpression, SpecExpression, SpecProposition};
    let SpecProposition::Comparison {
        left,
        operator: ComparisonOperator::Equal,
        right,
    } = clause
    else {
        return false;
    };
    let matches_name = |term: &SpecExpression| matches!(term, SpecExpression::ProgramExpression(ProgramExpression::Variable(actual)) if actual == name);
    let constant = if matches_name(left) {
        right
    } else if matches_name(right) {
        left
    } else {
        return false;
    };
    match constant {
        SpecExpression::Value(value)
        | SpecExpression::ProgramExpression(ProgramExpression::Value(value)) => {
            value.pointer().is_some_and(|p| p.is_null())
                || value
                    .int32_word()
                    .and_then(|word| word.written_literal_bits())
                    == Some((super::MachineIntegerType::Int32, 0))
        }
        _ => false,
    }
}

/// The proof of a transparent forwarding body. The declared invocation
/// specifies the substitution of parameters. This record ties it to a
/// particular direct call whose status is returned unmodified. Only that
/// call can use the abstract input and output in a modular body proof.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct ForwardedInvocation {
    pub(in crate::kernel) callee: String,
    pub(in crate::kernel) call: u32,
    pub(in crate::kernel) operation: ThreadOperation,
    pub(in crate::kernel) binder: super::ResourceBinder,
    pub(in crate::kernel) worker: Option<String>,
}

impl ForwardedInvocation {
    pub(in crate::kernel) fn link(
        function: &super::ProgramFunction,
        transfer: &DependentTransfer,
        runtime: &ThreadRuntimeBinding,
    ) -> Result<Self, &'static str> {
        use super::{
            CallDispatch, DeferredWorker, ProgramExpression as E, ProgramStatement as S,
            ResourceTransferRole::{Consume, Produce},
            StepOrigin, TransferSource,
        };
        let invalid = "a completion helper must directly return the declared invocation and status";
        let contract = function.contract_interface();
        // No additional effects can be attached to the forwarded call.
        // Its caller checks the slot, the selected worker's complete
        // precondition and the deferred resource map together.
        if contract.return_type() != ProgramType::Int32
            || !contract.resource_requires().is_empty()
            || !contract.resource_ensures().is_empty()
            || !contract.contract_requires().is_empty()
            || !contract.contract_mutable().is_empty()
            || transfer.optional
            || transfer.identity.authority().is_none()
        {
            return Err(invalid);
        }
        let S::Seq(items) = function.body() else {
            return Err(invalid);
        };
        if items.len() != 2 {
            return Err(invalid);
        }
        let S::CallResult {
            call,
            function_name,
            arguments,
            callee: None,
            dispatch: CallDispatch::Direct,
            result_type: Some(ProgramType::Int32),
            aggregate_layout: None,
            result_aggregate_layout: None,
            ..
        } = items.first().as_ref()
        else {
            return Err(invalid);
        };
        let S::Return(E::StepResult {
            step,
            origin: StepOrigin::Call(origin),
            ends: true,
        }) = items.get(1).unwrap().as_ref()
        else {
            return Err(invalid);
        };
        if step != call || origin != function_name {
            return Err(invalid);
        }
        let operation = runtime.thread_operation(function_name).ok_or(invalid)?;
        let params = contract.parameters();
        let parameter = |e: &E, index: usize, ty| {
            params.get(index).is_some_and(|p| {
                p.program_type() == ty && matches!(e, E::Variable(name) if name == p.binding_name())
            })
        };
        fn null(e: &E) -> bool {
            match e {
                E::Cast {
                    expression,
                    target_type: ProgramType::Pointer(_),
                    ..
                } => null(expression),
                E::Value(v) => {
                    v.value().pointer().is_some_and(|p| p.is_null())
                        || v.value()
                            .written_machine()
                            .and_then(|(_, w)| w.written_literal_bits())
                            == Some((super::MachineIntegerType::Int32, 0))
                }
                _ => false,
            }
        }
        let worker = match (
            operation,
            transfer.role,
            &transfer.source,
            arguments.as_slice(),
        ) {
            (
                ThreadOperation::Create,
                Produce,
                TransferSource::Suspend {
                    slot,
                    worker: DeferredWorker::Direct(worker),
                    argument,
                },
                [out, attr, E::FunctionAddress(actual), arg],
            ) if params.len() == 2
                && slot != argument
                && parameter(out, *slot, ProgramType::UInt64.ptr())
                && parameter(arg, *argument, ProgramType::Void.ptr())
                && null(attr)
                && worker == actual
                && contract.contract_ensures().is_empty() =>
            {
                Some(actual.clone())
            }
            (
                ThreadOperation::Join,
                Consume,
                TransferSource::Completion { handle },
                [child, result],
            ) if params.len() == 1
                && parameter(child, *handle, ProgramType::UInt64)
                && null(result)
                && matches!(contract.contract_ensures(), [] | [_])
                && contract
                    .contract_ensures()
                    .iter()
                    .all(|p| equals_zero(p, &super::CONTRACT_RESULT)) =>
            {
                None
            }
            _ => return Err(invalid),
        };
        Ok(Self {
            callee: function_name.clone(),
            call: *call,
            operation,
            binder: transfer.identity,
            worker,
        })
    }
}

/// Kernel fixtures exercise the modeled thread operations, without depending
/// on a C target, headers, or a particular frontend's binding identity.
#[cfg(test)]
pub(super) fn test_thread_runtime() -> ThreadRuntimeBinding {
    let mut runtime = ThreadRuntimeBinding::new(
        [
            ("pthread_create", ThreadOperation::Create),
            ("pthread_join", ThreadOperation::Join),
            (
                "pthread_mutex_init",
                ThreadOperation::Mutex(MutexOperation::Init),
            ),
            (
                "pthread_mutex_lock",
                ThreadOperation::Mutex(MutexOperation::Lock),
            ),
            (
                "pthread_mutex_unlock",
                ThreadOperation::Mutex(MutexOperation::Unlock),
            ),
            (
                "pthread_mutex_destroy",
                ThreadOperation::Mutex(MutexOperation::Destroy),
            ),
        ]
        .map(|(name, operation)| (name.to_owned(), RuntimeOperation::Thread(operation))),
        "test-pthread".to_owned(),
    );
    // The kernel-only fixtures step positionally. Named contract fixtures
    // exercise the actual declarations in the surface tests.
    let mut ids = runtime_binder_ids();
    for (name, arity) in [
        ("pthread_mutex_init", 2),
        ("pthread_mutex_lock", 1),
        ("pthread_mutex_unlock", 1),
        ("pthread_mutex_destroy", 1),
        ("pthread_create", 4),
        ("pthread_join", 2),
    ] {
        let parameters = (0..arity)
            .map(|index| super::ProgramParameter::new(format!("p{index}"), ProgramType::Void.ptr()))
            .collect();
        let mut contract = FunctionContractInterface::new(ProgramType::Int32, parameters);
        use super::{DeferredWorker, ResourceBinder, ResourceTransferRole::*, TransferSource};
        let invocation = match runtime.thread_operation(name) {
            Some(ThreadOperation::Create) => Some((
                Produce,
                TransferSource::Suspend {
                    slot: 0,
                    worker: DeferredWorker::Parameter(2),
                    argument: 3,
                },
            )),
            Some(ThreadOperation::Join) => {
                Some((Consume, TransferSource::Completion { handle: 0 }))
            }
            _ => None,
        };
        if let Some((role, source)) = invocation {
            contract.dependent_transfers = vec![DependentTransfer {
                identity: ResourceBinder::Authority(ids.authority()),
                name: "completion".into(),
                role,
                source,
                optional: false,
            }]
            .into();
        }
        Arc::make_mut(&mut runtime.contracts).insert(name.into(), contract);
    }
    runtime
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn a_binding_resolves_only_the_names_it_binds() {
        let binding = ThreadRuntimeBinding::new(
            [
                (
                    "spawn".to_string(),
                    RuntimeOperation::Thread(ThreadOperation::Create),
                ),
                (
                    "publish".to_string(),
                    RuntimeOperation::Publication(PublicationOperation::Store),
                ),
            ],
            "test".into(),
        );
        assert_eq!(
            binding.thread_operation("spawn"),
            Some(ThreadOperation::Create)
        );
        assert_eq!(binding.thread_operation("publish"), None);
        assert_eq!(
            binding.publication_operation("publish"),
            Some(PublicationOperation::Store)
        );
        assert_eq!(binding.operation("pthread_create"), None);
    }
}
