//! A shared input lends the right to make an atomic update. The root has
//! no readable projections and no local close right. The folded support
//! continues to reserve its footprint in the ordinary resource partition.
//! The loan names its identity and fixed arguments, never a stable model.
use super::*;
use crate::kernel::{InstanceId, ResourceInstance};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct SharedInput {
    pub(super) authority: BorrowAuthorityBinding,
    family: Arc<str>,
    arguments: crate::kernel::ResourceArguments,
}

impl BorrowLedger {
    pub(in crate::kernel) fn borrow_shared_input(
        &self,
        holder: BorrowParticipantId,
        support: ResourceOccurrenceId,
        instance: &ResourceInstance,
    ) -> Result<Self, BorrowRefusal> {
        self.require_participant(holder)?;
        if support == ResourceOccurrenceId::default()
            || self
                .storage
                .data
                .shared_inputs
                .contains_key(&instance.identity())
        {
            return Err(BorrowRefusal::MissingBacking);
        }
        let (scope, borrow, share) = self.next_borrow_ids();
        let mut data = self.storage.data.clone();
        let record = BorrowRecord::contract_input(scope, support);
        Self::install_root(&mut data, borrow, share, holder, record, false)?;
        data.shared_inputs = data.shared_inputs.with_inserted(
            instance.identity(),
            SharedInput {
                authority: BorrowAuthorityBinding {
                    borrow,
                    scope,
                    share,
                    support,
                },
                family: Arc::from(instance.name()),
                arguments: instance.arguments().clone(),
            },
        );
        Ok(Self {
            storage: Arc::new(BorrowLedgerStorage {
                state: BorrowLedgerStateId::fresh(),
                data,
            }),
        })
    }
}

impl ExecutionState {
    /// Identities here are actuals, after resolving any formal call map.
    pub fn is_shared_input(&self, identity: InstanceId) -> bool {
        self.borrow_ledger()
            .is_some_and(|ledger| ledger.storage.data.shared_inputs.contains_key(&identity))
    }

    pub(in crate::kernel) fn check_shared_input(
        &self,
        instance: &ResourceInstance,
    ) -> Result<(), BorrowRefusal> {
        let ledger = self.borrow_ledger().ok_or(BorrowRefusal::MissingBorrow)?;
        let input = ledger
            .storage
            .data
            .shared_inputs
            .get(&instance.identity())
            .ok_or(BorrowRefusal::MissingBorrowBinding)?;
        let holder = self
            .borrow_participant()
            .ok_or(BorrowRefusal::MissingBorrowBinding)?;
        ledger.validate_authority_binding(input.authority, holder)?;
        if input.family.as_ref() != instance.name() || &input.arguments != instance.arguments() {
            return Err(BorrowRefusal::MissingBacking);
        }
        Ok(())
    }
}
