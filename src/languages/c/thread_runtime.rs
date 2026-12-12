//! Explicit C thread-runtime assumptions. The modeled binding is a conditional
//! client-verification profile; no native pthread implementation is certified.

use crate::kernel::{
    CExpression, CFunctionContractInterface, CParameter, CResourceAccessMode, CResourceQuantity,
    CResourceSnapshot, CResourceSpec, CResourceTerm, CResourceTransferRole, CType, Variable,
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

    pub(crate) fn for_function_name(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|op| op.name() == name)
    }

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
    pub(crate) fn interface(self) -> &'static CFunctionContractInterface {
        use std::sync::OnceLock;
        static INTERFACES: [OnceLock<CFunctionContractInterface>; MutexOperation::ALL.len()] =
            [const { OnceLock::new() }; MutexOperation::ALL.len()];
        INTERFACES[self as usize].get_or_init(|| self.build_interface())
    }

    fn build_interface(self) -> CFunctionContractInterface {
        use CResourceSnapshot::{Current, Entry, Post};
        use CResourceTransferRole::{Borrow, Consume, Produce};
        let mut parameters = vec![CParameter::new("mutex", CType::VoidPointer)];
        if self == Self::Init {
            parameters.push(
                CParameter::new("attributes", CType::VoidPointer).with_pointee_constant(true),
            );
        }
        let mut interface = CFunctionContractInterface::new(CType::Int32, parameters);
        interface.opaque_contract_supported = false;
        let mutex = || Box::new(CExpression::Variable("mutex".into()));
        let authority = |term, role, id, name: &str| {
            CResourceSpec::new(
                term,
                CResourceAccessMode::Own,
                CResourceQuantity::One,
                role,
                if role == Produce { Post } else { Entry },
            )
            .and_then(|spec| spec.with_mutex_authority_binding(Variable(id), name.into()))
            .expect("valid modeled mutex authority")
        };
        match self {
            Self::Init => interface.resource_ensures.push(authority(
                CResourceTerm::MutexLive {
                    mutex: mutex(),
                    snapshot: Current,
                },
                Produce,
                MUTEX_INIT_LIFETIME_BINDER_ID,
                "lifetime",
            )),
            Self::Destroy => interface.resource_requires.push(authority(
                CResourceTerm::MutexLive {
                    mutex: mutex(),
                    snapshot: Current,
                },
                Consume,
                MUTEX_DESTROY_LIFETIME_BINDER_ID,
                "lifetime",
            )),
            Self::Lock | Self::Unlock => {
                let acquiring = self == Self::Lock;
                let access = authority(
                    CResourceTerm::MutexUse {
                        mutex: mutex(),
                        snapshot: Current,
                        protected: None,
                    },
                    Borrow,
                    if acquiring {
                        MUTEX_LOCK_ACCESS_BINDER_ID
                    } else {
                        MUTEX_UNLOCK_ACCESS_BINDER_ID
                    },
                    "access",
                );
                interface.resource_requires.push(access.clone());
                interface.resource_ensures.push(access);
                let guard = CResourceTerm::MutexGuard {
                    mutex: mutex(),
                    snapshot: Current,
                };
                if acquiring {
                    interface.resource_ensures.push(authority(
                        guard,
                        Produce,
                        MUTEX_LOCK_GUARD_BINDER_ID,
                        "guard",
                    ));
                } else {
                    interface.resource_requires.push(authority(
                        guard,
                        Consume,
                        MUTEX_UNLOCK_GUARD_BINDER_ID,
                        "guard",
                    ));
                }
            }
        }
        interface
    }

    /// A borrowed ensure returns the input, without declaring another binder.
    pub(crate) fn authorities(self) -> impl Iterator<Item = &'static CResourceSpec> {
        let interface = self.interface();
        interface.resource_requires().iter().chain(
            interface
                .resource_ensures()
                .iter()
                .filter(|spec| spec.role() == CResourceTransferRole::Produce),
        )
    }

    /// The protected resource has no concrete schema until the caller
    /// supplies it. Keep its binder separate until contracts can quantify
    /// over resource types.
    pub(crate) fn state_binding(self) -> Option<(Variable, CResourceTransferRole)> {
        use CResourceTransferRole::{Consume, Produce};
        match self {
            Self::Init => Some((Variable(MUTEX_INIT_STATE_BINDER_ID), Consume)),
            Self::Lock => Some((Variable(MUTEX_LOCK_STATE_BINDER_ID), Produce)),
            Self::Unlock => Some((Variable(MUTEX_UNLOCK_STATE_BINDER_ID), Consume)),
            Self::Destroy => None,
        }
    }
}

/// Stable identities for contract-local binders. The init state identity
/// preserves the binder already used by the current publication transport.
pub const MUTEX_INIT_STATE_BINDER_ID: u64 = u64::MAX - 1;
pub const MUTEX_INIT_LIFETIME_BINDER_ID: u64 = u64::MAX - 3;
pub const MUTEX_LOCK_ACCESS_BINDER_ID: u64 = u64::MAX - 4;
pub const MUTEX_LOCK_GUARD_BINDER_ID: u64 = u64::MAX - 5;
pub const MUTEX_LOCK_STATE_BINDER_ID: u64 = u64::MAX - 6;
pub const MUTEX_UNLOCK_ACCESS_BINDER_ID: u64 = u64::MAX - 7;
pub const MUTEX_UNLOCK_GUARD_BINDER_ID: u64 = u64::MAX - 8;
pub const MUTEX_UNLOCK_STATE_BINDER_ID: u64 = u64::MAX - 9;
pub const MUTEX_DESTROY_LIFETIME_BINDER_ID: u64 = u64::MAX - 10;
/// The resource type an `atomic_init` call publishes through its flag.
pub const ATOMIC_INIT_PAYLOAD_BINDER_ID: u64 = u64::MAX - 13;

/// The C11 atomic operations of the one-shot publication subset.
pub const ATOMIC_INIT_NAME: &str = "atomic_init";
pub const ATOMIC_STORE_NAME: &str = "atomic_store_explicit";
pub const ATOMIC_LOAD_NAME: &str = "atomic_load_explicit";

/// The C11 atomic operations of the one-shot publication subset.
pub const PUBLICATION_OPERATIONS: [&str; 3] =
    [ATOMIC_INIT_NAME, ATOMIC_STORE_NAME, ATOMIC_LOAD_NAME];

/// The pthread functions the modeled-pthread runtime specifies. Their
/// bodies are not C sources; the trusted specification stands in for them.
pub const MODELED_PTHREAD_FUNCTIONS: [&str; 6] = [
    "pthread_create",
    "pthread_join",
    MutexOperation::Init.name(),
    MutexOperation::Lock.name(),
    MutexOperation::Unlock.name(),
    MutexOperation::Destroy.name(),
];

pub fn is_modeled_pthread_function(name: &str) -> bool {
    MODELED_PTHREAD_FUNCTIONS.contains(&name)
}

pub fn is_publication_operation(name: &str) -> bool {
    matches!(
        name,
        ATOMIC_INIT_NAME | ATOMIC_STORE_NAME | ATOMIC_LOAD_NAME
    )
}

/// Retained identity of the selected pthread declarations and trusted
/// modeled specification. A verifier attaches this only after checking
/// declaration provenance and call shapes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModeledPthreadBinding {
    pub target: super::target::CTarget,
    pub specification_version: u32,
    pub header_digest: [u8; 32],
    /// Click's `<stdatomic.h>` projection, which declares the modeled
    /// publication operations.
    pub atomic_header_digest: [u8; 32],
    pub specification_digest: [u8; 32],
    pub create_name: &'static str,
    pub join_name: &'static str,
    pub mutex_init_name: &'static str,
    pub mutex_lock_name: &'static str,
    pub mutex_unlock_name: &'static str,
    /// Storage extent fixed by the selected modeled pthread ABI.
    pub mutex_storage_bytes: u32,
    pub mutex_storage_alignment: u32,
    pub mutex_destroy_name: &'static str,
    pub requires_null_attributes: bool,
    pub requires_direct_worker: bool,
    pub requires_null_join_result: bool,
}

impl ModeledPthreadBinding {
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
            create_name: "pthread_create",
            join_name: "pthread_join",
            mutex_init_name: MutexOperation::Init.name(),
            mutex_lock_name: MutexOperation::Lock.name(),
            mutex_unlock_name: MutexOperation::Unlock.name(),
            mutex_storage_bytes: 40,
            mutex_storage_alignment: 8,
            mutex_destroy_name: MutexOperation::Destroy.name(),
            requires_null_attributes: true,
            requires_direct_worker: true,
            requires_null_join_result: true,
        }
    }

    pub fn identity(&self) -> String {
        let mut hasher = Sha256::new();
        for part in [
            b"click-modeled-pthread-binding-v2".as_slice(),
            self.target.name().as_bytes(),
            &self.specification_version.to_be_bytes(),
            &self.header_digest,
            &self.atomic_header_digest,
            &self.specification_digest,
            self.create_name.as_bytes(),
            self.join_name.as_bytes(),
            self.mutex_init_name.as_bytes(),
            self.mutex_lock_name.as_bytes(),
            self.mutex_unlock_name.as_bytes(),
            self.mutex_destroy_name.as_bytes(),
            &self.mutex_storage_bytes.to_be_bytes(),
            &self.mutex_storage_alignment.to_be_bytes(),
            &[
                self.requires_null_attributes as u8,
                self.requires_direct_worker as u8,
                self.requires_null_join_result as u8,
            ],
        ] {
            hasher.update((part.len() as u64).to_be_bytes());
            hasher.update(part);
        }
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
    use CResourceTransferRole::{Borrow, Consume, Produce};
    use MutexOperation::{Destroy, Init, Lock, Unlock};

    #[test]
    fn mutex_contracts_borrow_access_and_transfer_lifetimes_and_guards() {
        use crate::kernel::ResourceFamily::{MutexGuard, MutexLive, MutexUse};
        let clauses = |specs: &[CResourceSpec]| {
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
    fn call_maps_keep_the_existing_binder_identities() {
        let mut seen = std::collections::BTreeSet::new();
        for (op, name, arity, expected) in [
            (
                Init,
                "pthread_mutex_init",
                2,
                &[("lifetime", 3), ("state", 1)][..],
            ),
            (
                Lock,
                "pthread_mutex_lock",
                1,
                &[("access", 4), ("guard", 5), ("state", 6)],
            ),
            (
                Unlock,
                "pthread_mutex_unlock",
                1,
                &[("access", 7), ("guard", 8), ("state", 9)],
            ),
            (Destroy, "pthread_mutex_destroy", 1, &[("lifetime", 10)]),
        ] {
            assert_eq!(MutexOperation::for_function_name(name), Some(op));
            assert_eq!(op.interface().parameters().len(), arity);
            assert!(!op.interface().opaque_contract_supported());
            let actual = op
                .authorities()
                .map(|spec| spec.mutex_authority_binding().unwrap())
                .chain(op.state_binding().map(|(id, _)| (id, "state")))
                .collect::<Vec<_>>();
            assert_eq!(actual.len(), expected.len());
            for ((id, binder), &(expected_name, offset)) in actual.into_iter().zip(expected) {
                assert_eq!((id, binder), (Variable(u64::MAX - offset), expected_name));
                assert!(seen.insert(id));
            }
        }
    }
}
