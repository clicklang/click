//! Explicit C thread-runtime assumptions. The modeled binding is a conditional
//! client-verification profile; no native pthread implementation is certified.

use crate::kernel::{
    FunctionContractInterface, InstanceId, ProgramParameter, ProgramType, ResourceAccessMode,
    ResourceBinderIds, ResourceQuantity, ResourceSpec, ResourceStateSource, ResourceTerm,
    ResourceTransferRole,
};
use sha2::{Digest, Sha256};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MutexOperation {
    Init,
    Lock,
    Unlock,
    Destroy,
}

impl MutexOperation {
    pub const ALL: [Self; 4] = [Self::Init, Self::Lock, Self::Unlock, Self::Destroy];

    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::Init => "pthread_mutex_init",
            Self::Lock => "pthread_mutex_lock",
            Self::Unlock => "pthread_mutex_unlock",
            Self::Destroy => "pthread_mutex_destroy",
        }
    }

    /// The named authority part of the runtime contract. Storage, return
    /// values and synchronization are still handled by the trusted transition.
    /// Never apply this partial interface as a standalone extern assumption.
    pub(crate) fn interface(self) -> &'static FunctionContractInterface {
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
    pub(crate) fn authorities(self) -> impl Iterator<Item = &'static ResourceSpec> {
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
    pub(crate) fn state_binding(self) -> Option<(InstanceId, ResourceTransferRole)> {
        RUNTIME_CONTRACTS.states[self as usize]
    }
}

/// Construct the declarations in one deterministic order, independent of
/// which operation a parser or a replay happens to request first.
struct RuntimeContracts {
    mutexes: [FunctionContractInterface; MutexOperation::ALL.len()],
    states: [Option<(InstanceId, ResourceTransferRole)>; MutexOperation::ALL.len()],
    atomic_payload: InstanceId,
}

static RUNTIME_CONTRACTS: std::sync::LazyLock<RuntimeContracts> =
    std::sync::LazyLock::new(RuntimeContracts::new);

impl RuntimeContracts {
    fn new() -> Self {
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
            atomic_payload: ids.instance(),
        }
    }
}

pub(crate) fn atomic_init_payload() -> InstanceId {
    RUNTIME_CONTRACTS.atomic_payload
}

/// The C11 atomic operations of the one-shot publication subset.
pub const ATOMIC_INIT_NAME: &str = "atomic_init";
pub const ATOMIC_STORE_NAME: &str = "atomic_store_explicit";
pub const ATOMIC_LOAD_NAME: &str = "atomic_load_explicit";

/// The C11 atomic operations of the one-shot publication subset.
pub const PUBLICATION_OPERATIONS: [&str; 3] =
    [ATOMIC_INIT_NAME, ATOMIC_STORE_NAME, ATOMIC_LOAD_NAME];

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PthreadOperation {
    Create,
    Join,
    Mutex(MutexOperation),
}

impl PthreadOperation {
    pub(crate) const fn name(self) -> &'static str {
        match self {
            Self::Create => "pthread_create",
            Self::Join => "pthread_join",
            Self::Mutex(op) => op.name(),
        }
    }

    /// These are the two thread functions whose local shadowing the C
    /// frontend tracks before it knows whether this runtime is selected.
    pub(crate) fn is_thread_function(name: &str) -> bool {
        name == Self::Create.name() || name == Self::Join.name()
    }

    fn all() -> impl Iterator<Item = Self> {
        [Self::Create, Self::Join]
            .into_iter()
            .chain(MutexOperation::ALL.map(Self::Mutex))
    }

    pub(crate) fn for_name(name: &str) -> Option<Self> {
        Self::all().find(|op| op.name() == name)
    }
}

pub(crate) fn modeled_pthread_functions() -> impl Iterator<Item = &'static str> {
    PthreadOperation::all().map(PthreadOperation::name)
}

pub fn is_modeled_pthread_function(name: &str) -> bool {
    PthreadOperation::for_name(name).is_some()
}

/// The layout of the only supported modeled pthread ABI, also used when
/// checking abstract resource contracts without a concrete runtime ledger.
pub(crate) const MUTEX_STORAGE_BYTES: u32 = 40;
pub(crate) const MUTEX_STORAGE_ALIGNMENT: u32 = 8;

pub fn is_publication_operation(name: &str) -> bool {
    matches!(
        name,
        ATOMIC_INIT_NAME | ATOMIC_STORE_NAME | ATOMIC_LOAD_NAME
    )
}

/// Retained identity of the selected pthread declarations and trusted
/// modeled specification. A verifier attaches this only after checking
/// declaration origin and call shapes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModeledPthreadBinding {
    pub target: super::target::CTarget,
    pub specification_version: u32,
    pub header_digest: [u8; 32],
    /// Click's `<stdatomic.h>` projection, which declares the modeled
    /// publication operations.
    pub atomic_header_digest: [u8; 32],
    pub specification_digest: [u8; 32],
    pub requires_null_attributes: bool,
    pub requires_direct_worker: bool,
    pub requires_null_join_result: bool,
}

impl ModeledPthreadBinding {
    pub(crate) fn operation(&self, name: &str) -> Option<PthreadOperation> {
        PthreadOperation::for_name(name)
    }

    pub fn builtin() -> Self {
        Self {
            target: super::target::CTarget::X86_64LinuxUserspace,
            specification_version: 11,
            header_digest: Sha256::digest(include_str!("modeled_pthread.h").as_bytes()).into(),
            atomic_header_digest: Sha256::digest(include_str!("modeled_stdatomic.h").as_bytes())
                .into(),
            specification_digest: Sha256::digest(
                include_str!("modeled_pthread_spec.md").as_bytes(),
            )
            .into(),
            requires_null_attributes: true,
            requires_direct_worker: true,
            requires_null_join_result: true,
        }
    }

    pub fn identity(&self) -> String {
        let mut hasher = Sha256::new();
        let mut add = |part: &[u8]| {
            hasher.update((part.len() as u64).to_be_bytes());
            hasher.update(part);
        };
        add(b"click-modeled-pthread-binding-v2");
        add(self.target.name().as_bytes());
        add(&self.specification_version.to_be_bytes());
        add(&self.header_digest);
        add(&self.atomic_header_digest);
        add(&self.specification_digest);
        for name in modeled_pthread_functions() {
            add(name.as_bytes());
        }
        add(&MUTEX_STORAGE_BYTES.to_be_bytes());
        add(&MUTEX_STORAGE_ALIGNMENT.to_be_bytes());
        add(&[
            self.requires_null_attributes as u8,
            self.requires_direct_worker as u8,
            self.requires_null_join_result as u8,
        ]);
        format!("modeled-pthread:{:x}", hasher.finalize())
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum CThreadRuntime {
    #[default]
    None,
    ModeledPthread,
}

impl CThreadRuntime {
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "modeled-pthread" => Some(Self::ModeledPthread),
            _ => None,
        }
    }

    pub const fn name(self) -> Option<&'static str> {
        match self {
            Self::None => None,
            Self::ModeledPthread => Some("modeled-pthread"),
        }
    }

    /// Participates in both proof and incremental-session identities. The
    /// actual built-in declarations and specification bytes invalidate a
    /// cached modeled proof when either changes.
    pub fn identity_suffix(self) -> Option<String> {
        match self {
            Self::None => None,
            Self::ModeledPthread => Some(ModeledPthreadBinding::builtin().identity()),
        }
    }

    pub const fn assumption(self) -> Option<&'static str> {
        match self {
            Self::None => None,
            Self::ModeledPthread => Some(
                "modeled-pthread v11: pthread create/join, shared mutex calls, and one-shot atomic publication obey the trusted Click specification; proofs assume a C library that implements it",
            ),
        }
    }
}

#[cfg(test)]
mod assumption_tests {
    use super::*;

    #[test]
    fn the_runtime_assumption_names_the_builtin_specification_version() {
        let version = ModeledPthreadBinding::builtin().specification_version;
        let assumption = CThreadRuntime::ModeledPthread
            .assumption()
            .expect("the modeled runtime states its assumption");
        assert!(
            assumption.starts_with(&format!("modeled-pthread v{version}:")),
            "{assumption}"
        );
    }
}

#[cfg(test)]
mod mutex_contract_tests {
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
        assert_eq!(atomic_init_payload(), rebuilt.atomic_payload);
        assert!(seen.insert(atomic_init_payload().variable()));
        let mut source = ResourceBinderIds::default();
        for _ in 0..seen.len() {
            assert!(!seen.contains(&source.instance().variable()));
        }
    }

    #[test]
    fn modeled_binding_resolves_the_six_header_operations() {
        let binding = ModeledPthreadBinding::builtin();
        for (name, op) in [
            ("pthread_create", PthreadOperation::Create),
            ("pthread_join", PthreadOperation::Join),
            ("pthread_mutex_init", PthreadOperation::Mutex(Init)),
            ("pthread_mutex_lock", PthreadOperation::Mutex(Lock)),
            ("pthread_mutex_unlock", PthreadOperation::Mutex(Unlock)),
            ("pthread_mutex_destroy", PthreadOperation::Mutex(Destroy)),
        ] {
            assert_eq!(binding.operation(name), Some(op));
        }
        assert_eq!(binding.operation("pthread_mutex_trylock"), None);
    }
}
