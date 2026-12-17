//! The kernel's model of a thread runtime: thread creation and join, shared
//! mutexes, and one-shot atomic publication. A front end binds its library's
//! function names to these operations ([`ThreadRuntimeBinding`]); the kernel
//! decides from the operation, never from a library's names.

use super::{
    FunctionContractInterface, InstanceId, ProgramParameter, ProgramType, ResourceAccessMode,
    ResourceBinderIds, ResourceQuantity, ResourceSpec, ResourceStateSource, ResourceTerm,
    ResourceTransferRole,
};
use std::sync::Arc;

/// The storage a modeled mutex object occupies. A binding's mutex type must
/// have this size and alignment; the front end checks its declaration.
pub const MUTEX_STORAGE_BYTES: u32 = 40;
pub const MUTEX_STORAGE_ALIGNMENT: u32 = 8;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MutexOperation {
    Init,
    Lock,
    Unlock,
    Destroy,
}

impl MutexOperation {
    pub const ALL: [Self; 4] = [Self::Init, Self::Lock, Self::Unlock, Self::Destroy];

    /// The named authority part of the runtime contract. Storage, return
    /// values and synchronization are still handled by the trusted transition.
    /// Never apply this partial interface as a standalone extern assumption.
    pub fn interface(self) -> &'static FunctionContractInterface {
        &RUNTIME_CONTRACTS.mutexes[self as usize]
    }

    fn build_interface(self, ids: &mut ResourceBinderIds) -> FunctionContractInterface {
        use ResourceStateSource::{Current, Entry, Post};
        use ResourceTransferRole::{Borrow, Consume, Produce};
        let mut parameters = vec![ProgramParameter::new("mutex", ProgramType::VoidPointer)];
        if self == Self::Init {
            parameters.push(
                ProgramParameter::new("attributes", ProgramType::VoidPointer)
                    .with_pointee_constant(true),
            );
        }
        let mut interface = FunctionContractInterface::new(ProgramType::Int32, parameters);
        interface.opaque_contract_supported = false;
        let mutex = || Box::new(crate::kernel::program_expression::variable("mutex"));
        let mut authority = |term, role, name: &str| {
            ResourceSpec::new(
                term,
                ResourceAccessMode::Own,
                ResourceQuantity::One,
                role,
                if role == Produce { Post } else { Entry },
            )
            .and_then(|spec| spec.with_mutex_authority_binding(ids.authority(), name.into()))
            .expect("valid modeled mutex authority")
        };
        match self {
            Self::Init => interface.resource_ensures.push(authority(
                ResourceTerm::MutexLive {
                    mutex: mutex(),
                    state_source: Current,
                },
                Produce,
                "lifetime",
            )),
            Self::Destroy => interface.resource_requires.push(authority(
                ResourceTerm::MutexLive {
                    mutex: mutex(),
                    state_source: Current,
                },
                Consume,
                "lifetime",
            )),
            Self::Lock | Self::Unlock => {
                let acquiring = self == Self::Lock;
                let access = authority(
                    ResourceTerm::MutexUse {
                        mutex: mutex(),
                        state_source: Current,
                        protected: None,
                    },
                    Borrow,
                    "access",
                );
                interface.resource_requires.push(access.clone());
                interface.resource_ensures.push(access);
                let guard = ResourceTerm::MutexGuard {
                    mutex: mutex(),
                    state_source: Current,
                };
                if acquiring {
                    interface
                        .resource_ensures
                        .push(authority(guard, Produce, "guard"));
                } else {
                    interface
                        .resource_requires
                        .push(authority(guard, Consume, "guard"));
                }
            }
        }
        interface
    }

    /// A borrowed ensure returns the input, without declaring another binder.
    pub fn authorities(self) -> impl Iterator<Item = &'static ResourceSpec> {
        let interface = self.interface();
        interface.resource_requires().iter().chain(
            interface
                .resource_ensures()
                .iter()
                .filter(|spec| spec.role() == ResourceTransferRole::Produce),
        )
    }

    /// The protected resource has no concrete schema until the caller
    /// supplies it. Keep its binder separate until contracts can quantify
    /// over resource types.
    pub fn state_binding(self) -> Option<(InstanceId, ResourceTransferRole)> {
        RUNTIME_CONTRACTS.states[self as usize]
    }
}

/// Construct the declarations in one deterministic order, independent of
/// which operation a parser or a replay happens to request first.
pub(crate) struct RuntimeContracts {
    pub(crate) mutexes: [FunctionContractInterface; MutexOperation::ALL.len()],
    pub(crate) states: [Option<(InstanceId, ResourceTransferRole)>; MutexOperation::ALL.len()],
    pub(crate) publication_payload: InstanceId,
}

static RUNTIME_CONTRACTS: std::sync::LazyLock<RuntimeContracts> =
    std::sync::LazyLock::new(RuntimeContracts::new);

impl RuntimeContracts {
    pub(crate) fn new() -> Self {
        use ResourceTransferRole::{Consume, Produce};
        let mut ids = ResourceBinderIds::runtime();
        let mutexes = MutexOperation::ALL.map(|op| op.build_interface(&mut ids));
        let states = MutexOperation::ALL.map(|op| match op {
            MutexOperation::Init | MutexOperation::Unlock => Some((ids.instance(), Consume)),
            MutexOperation::Lock => Some((ids.instance(), Produce)),
            MutexOperation::Destroy => None,
        });
        Self {
            mutexes,
            states,
            publication_payload: ids.instance(),
        }
    }
}

/// The binder of the resource a publication's initialization names.
pub fn publication_payload() -> InstanceId {
    RUNTIME_CONTRACTS.publication_payload
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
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
    identity: String,
}

impl ThreadRuntimeBinding {
    pub fn new(
        names: impl IntoIterator<Item = (String, RuntimeOperation)>,
        identity: String,
    ) -> Self {
        Self {
            names: names.into_iter().collect(),
            identity,
        }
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

/// Kernel fixtures exercise the modeled thread operations, without depending
/// on a C target, headers, or a particular frontend's binding identity.
#[cfg(test)]
pub(super) fn test_thread_runtime() -> ThreadRuntimeBinding {
    ThreadRuntimeBinding::new(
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
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use MutexOperation::{Destroy, Init, Lock, Unlock};
    use ResourceTransferRole::{Borrow, Consume, Produce};

    #[test]
    fn mutex_contracts_borrow_access_and_transfer_lifetimes_and_guards() {
        use crate::kernel::ResourceFamily::{MutexGuard, MutexLive, MutexUse};
        let clauses = |specs: &[ResourceSpec]| {
            specs
                .iter()
                .map(|spec| (spec.family(), spec.role()))
                .collect::<Vec<_>>()
        };
        assert!(Init.interface().resource_requires().is_empty());
        assert_eq!(
            clauses(Init.interface().resource_ensures()),
            [(MutexLive, Produce)]
        );
        assert_eq!(
            clauses(Destroy.interface().resource_requires()),
            [(MutexLive, Consume)]
        );
        assert!(Destroy.interface().resource_ensures().is_empty());
        assert_eq!(
            clauses(Lock.interface().resource_requires()),
            [(MutexUse, Borrow)]
        );
        assert_eq!(
            clauses(Lock.interface().resource_ensures()),
            [(MutexUse, Borrow), (MutexGuard, Produce)]
        );
        assert_eq!(
            clauses(Unlock.interface().resource_requires()),
            [(MutexUse, Borrow), (MutexGuard, Consume)]
        );
        assert_eq!(
            clauses(Unlock.interface().resource_ensures()),
            [(MutexUse, Borrow)]
        );
        for op in [Lock, Unlock] {
            assert_eq!(
                op.interface().resource_requires()[0],
                op.interface().resource_ensures()[0]
            );
        }
    }

    #[test]
    fn runtime_binders_are_distinct_and_reproducible() {
        let rebuilt = RuntimeContracts::new();
        let mut seen = std::collections::BTreeSet::new();
        for (index, op) in MutexOperation::ALL.into_iter().enumerate() {
            assert_eq!(op.interface(), &rebuilt.mutexes[index]);
            assert_eq!(op.state_binding(), rebuilt.states[index]);
            assert_eq!(
                op.interface().parameters().len(),
                if op == Init { 2 } else { 1 }
            );
            assert!(!op.interface().opaque_contract_supported());
            for spec in op.authorities() {
                assert!(seen.insert(spec.binding_identity().unwrap().variable()));
            }
            if let Some((id, _)) = op.state_binding() {
                assert!(seen.insert(id.variable()));
            }
        }
        assert_eq!(publication_payload(), rebuilt.publication_payload);
        assert!(seen.insert(publication_payload().variable()));
        let mut source = ResourceBinderIds::default();
        for _ in 0..seen.len() {
            assert!(!seen.contains(&source.instance().variable()));
        }
    }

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
