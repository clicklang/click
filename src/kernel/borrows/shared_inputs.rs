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
        self.install_shared_input(holder, support, instance, false)
    }

    fn install_shared_input(
        &self,
        holder: BorrowParticipantId,
        support: ResourceOccurrenceId,
        instance: &ResourceInstance,
        local: bool,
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
        let mut record = BorrowRecord::contract_input(scope, support);
        if local {
            record.origin = BorrowOrigin::LocalStorage(holder);
        }
        Self::install_root(
            &mut data,
            borrow,
            share,
            holder,
            record,
            false,
            Some(instance.identity()),
        )?;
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
    /// A locally owned invariant stays opaque from the first successful
    /// launch through the join that reunites the root. A failed launch
    /// discards the tentative ledger along with its worker partition.
    pub(in crate::kernel) fn lend_worker_input(
        &mut self,
        identity: InstanceId,
    ) -> Result<(), &'static str> {
        if self.is_shared_input(identity) {
            return Ok(());
        }
        let instance = self
            .owned_resource_instance(identity)
            .ok_or("worker needs an owned invariant")?;
        let fact = ResourceFact::own(Resource::Instance(instance.clone()));
        let (support, _) = self
            .resources()
            .unique_owned_occurrence_for_fact(&fact)
            .ok_or("worker needs one folded invariant")?;
        let ledger = self
            .borrow_ledger()
            .ok_or("worker needs a borrow ledger")?
            .install_shared_input(
                self.borrow_participant().ok_or("missing worker lender")?,
                support,
                instance,
                true,
            )
            .map_err(|_| "cannot lend the selected invariant to a worker")?;
        let resources = self
            .resources()
            .clone()
            .without_memory_views_supported_by_occurrence(support);
        *self = self
            .clone()
            .with_resource_context(resources)
            .with_borrow_ledger(Some(ledger));
        Ok(())
    }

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

impl BorrowLedgerData {
    /// A split leaves the left leaf available to the parent. A join
    /// restores the common ancestor only when its sibling has returned.
    pub(super) fn follow_shared_input(
        &mut self,
        identity: InstanceId,
        from: BorrowShareId,
        to: BorrowShareId,
    ) -> Result<(), BorrowRefusal> {
        let mut input = self
            .shared_inputs
            .get(&identity)
            .ok_or(BorrowRefusal::MissingBorrowBinding)?
            .clone();
        if input.authority.share != from {
            return Err(BorrowRefusal::MissingBorrowBinding);
        }
        input.authority.share = to;
        self.shared_inputs = self.shared_inputs.with_inserted(identity, input);
        Ok(())
    }
}

impl StableViewTransferPlan {
    /// Split the loan that travelled with the checked call. The parent
    /// keeps its original opaque support. The worker retains one share
    /// until collection, with no second folded owner to publish at join.
    pub(in crate::kernel) fn split_suspended_shared_inputs(
        &mut self,
        caller: &ResourceContext,
        mut outputs: ResourceContext,
        assumptions: &PureFactContext,
    ) -> Result<ResourceContext, &'static str> {
        for (source, share) in &mut self.transferred_shares {
            crate::instrumentation::record_deterministic_work(1);
            let original = caller
                .owned_fact_for_occurrence(*source)
                .ok_or("worker shared input lost its backing")?;
            let Resource::Instance(instance) = original.resource() else {
                return Err("worker shared input requires a folded instance");
            };
            let returned = outputs
                .owned_instance(instance.identity())
                .ok_or("worker must return its shared input")?;
            let returned = ResourceFact::own(Resource::Instance(returned.clone()));
            outputs = outputs
                .without_exact_representation(&returned)
                .ok_or("worker must return the selected shared input")?;
            let (split, _, worker) = self
                .ledger
                .split(*share, self.callee, self.caller, self.callee)
                .map_err(|_| "worker shared loan is unavailable")?;
            self.ledger = self
                .ledger
                .apply(&split)
                .map_err(|_| "cannot split the shared loan")?;
            self.entry_transitions.push(split);
            *share = worker;
            // A local owner will recover this instance after the last join.
            // Reserve the fresh, opaque return model, never its pre-spawn fields.
            let local = self
                .ledger
                .storage
                .data
                .shared_inputs
                .get(&instance.identity())
                .and_then(|input| self.ledger.storage.data.scopes.get(&input.authority.scope))
                .is_some_and(|scope| scope.close_right == Some(self.caller));
            let support = RecoveredEscrow::root(
                if local { returned } else { original.clone() },
                *source,
                None,
            );
            self.caller_resources_after_requirements = self
                .caller_resources_after_requirements
                .clone()
                .restore_checked_escrow(&support, assumptions)
                .map_err(|_| "cannot retain the shared input's support")?;
        }
        Ok(outputs)
    }
}
