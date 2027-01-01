//! Opaque mutex protocols supplied by an independent contract input.
//!
//! A rooted use input authenticates its protected resource type. Acquisitions
//! produce fresh folded state; releases consume an owned instance of that type
//! while retaining the caller's lifetime obligation.

use super::*;
use crate::kernel::borrows::{
    BorrowRefusal, CheckedBorrowCallEvidence, CheckedBorrowCallEvidenceSequence,
    CheckedBorrowTransition, append_checked_borrow_evidence,
    empty_checked_borrow_evidence_sequence,
};

/// A description backed by one actual, rooted use input, not by its address.
/// It supplies neither lifecycle ownership nor protected memory ownership.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AssumedMutexProtocol {
    pub(super) usage: MutexUseBinding,
    pub(super) holder: BorrowParticipantId,
    pub(super) use_fact: ResourceFact,
    pub(super) lifetime: ResourceFact,
}

/// An exact acquisition receipt. The guard atom and its borrow hold must also
/// remain in the state; copying this receipt never copies ownership.
#[derive(Clone, Debug)]
pub(super) struct AssumedMutexGuard {
    pub(super) protocol: AssumedMutexProtocol,
    pub(super) fact: ResourceFact,
    pub(super) hold: BorrowHoldId,
    pub(super) payload: Option<crate::kernel::ResourceInstance>,
    /// Exact imports this receipt can return on a checked release.
    populations: Vec<crate::kernel::ResourceDescription>,
}

pub(super) struct AssumedMutexTransition {
    pub(super) state: ExecutionState,
    pub(super) evidence: CheckedBorrowCallEvidenceSequence,
}

impl AssumedMutexProtocol {
    pub(super) fn bind(
        state: &ExecutionState,
        usage: MutexUseBinding,
    ) -> Result<Self, MutexTransitionError> {
        if !state.preserves_mutex_protocols {
            return Err("abstract mutex protocols require independent contract input state".into());
        }
        let holder = state
            .borrow_participant
            .ok_or("missing mutex use participant")?;
        let borrows = state
            .borrow_ledger
            .as_ref()
            .ok_or("missing mutex use borrow")?;
        let use_fact = borrows.mutex_use_resource(usage, holder).map_err(|error| {
            MutexTransitionError::OwnedRefusal(format!("missing rooted mutex use input: {error}"))
        })?;
        let Resource::MutexUse(identity) = use_fact.resource() else {
            unreachable!()
        };
        if state
            .resources
            .unique_owned_occurrence_for_fact(&use_fact)
            .is_none()
        {
            return Err(MutexTransitionError::MissingUse(identity.mutex.clone()));
        }
        let initialization = identity
            .initialization
            .ok_or_else(|| MutexTransitionError::MissingUse(identity.mutex.clone()))?;
        let lifetime = ResourceFact::own(Resource::MutexLive(super::super::MutexIdentity {
            epoch: Some(initialization),
            mutex: identity.mutex.clone(),
        }));
        Ok(Self {
            usage,
            holder,
            use_fact,
            lifetime,
        })
    }

    pub(super) fn mutex(&self) -> &Address {
        let Resource::MutexUse(identity) = self.use_fact.resource() else {
            unreachable!()
        };
        &identity.mutex
    }

    pub(super) fn borrows<'a>(
        &self,
        state: &'a ExecutionState,
    ) -> Result<&'a BorrowLedger, MutexTransitionError> {
        let missing = || MutexTransitionError::MissingUse(self.mutex().clone());
        if !state.preserves_mutex_protocols
            || state.borrow_participant != Some(self.holder)
            || state
                .resources
                .unique_owned_occurrence_for_fact(&self.use_fact)
                .is_none()
        {
            return Err(missing());
        }
        let ledger = state.borrow_ledger.as_ref().ok_or_else(missing)?;
        if ledger
            .mutex_use_resource(self.usage, self.holder)
            .map_err(|_| missing())?
            != self.use_fact
        {
            return Err(missing());
        }
        Ok(ledger)
    }

    #[cfg(test)]
    pub(super) fn acquire(
        &self,
        state: &ExecutionState,
        assumptions: &PureFactContext,
    ) -> Result<(AssumedMutexTransition, AssumedMutexGuard), MutexTransitionError> {
        self.acquire_with_payload(
            state,
            assumptions,
            None,
            None,
            &mut crate::kernel::ExecutionBudget::beside_live_state(),
        )
    }

    /// Attach an acquisition to its exact use share. The guard and any
    /// protected ownership are supplied separately by the resource transfer.
    pub(super) fn hold(
        &self,
        state: &mut ExecutionState,
        fact: ResourceFact,
        payload: Option<crate::kernel::ResourceInstance>,
    ) -> Result<(AssumedMutexGuard, CheckedBorrowCallEvidenceSequence), MutexTransitionError> {
        let borrows = self.borrows(state)?;
        let (next, hold, transition) = borrows
            .hold_mutex_use_with_transition(self.usage, &self.lifetime, self.holder)
            .map_err(|_| MutexTransitionError::MissingUse(self.mutex().clone()))?;
        let evidence = self.evidence(borrows, transition, &next)?;
        state.borrow_ledger = Some(next);
        Ok((
            AssumedMutexGuard {
                protocol: self.clone(),
                fact,
                hold,
                payload,
                populations: Vec::new(),
            },
            evidence,
        ))
    }

    pub(super) fn discharge(
        &self,
        borrows: &BorrowLedger,
        hold: BorrowHoldId,
    ) -> Result<(BorrowLedger, CheckedBorrowCallEvidenceSequence), MutexTransitionError> {
        let (next, transition) = borrows
            .release_mutex_use_hold_with_transition(self.usage, &self.lifetime, hold, self.holder)
            .map_err(|_| MutexTransitionError::MissingGuard(self.mutex().clone()))?;
        let evidence = self.evidence(borrows, transition, &next)?;
        Ok((next, evidence))
    }

    pub(super) fn acquire_with_payload(
        &self,
        state: &ExecutionState,
        assumptions: &PureFactContext,
        definition: Option<&crate::kernel::CompositeResourceDefinition>,
        output: Option<crate::kernel::InstanceId>,
        budget: &mut crate::kernel::ExecutionBudget,
    ) -> Result<(AssumedMutexTransition, AssumedMutexGuard), MutexTransitionError> {
        let acquired_from = state.program_point().id();
        let borrows = self.borrows(state)?;
        // A hidden or removed guard still pins the scope. Do not decide local
        // heldness by merely searching the visible resource context.
        borrows
            .check_mutex_use_available(self.usage, self.holder, &state.resources)
            .map_err(|error| {
                MutexTransitionError::OwnedRefusal(format!(
                    "mutex_use has an outstanding mutex_guard or reborrow: {error}"
                ))
            })?;
        if state.resources.mutex_guard_at(self.mutex()).is_some() {
            return Err("mutex is already guarded".into());
        }
        let fact = fresh_assumed_guard(self.mutex())?;
        let (memory, payload) =
            self.acquire_payload(state, definition, output, acquired_from, budget)?;
        let resources = state
            .resources
            .clone()
            .try_compose_with_facts_delaying_normalization([fact.clone()], assumptions)
            .map_err(|error| {
                MutexTransitionError::OwnedRefusal(format!(
                    "mutex guard conflicts with current authority: {error}"
                ))
            })?;
        let mut state = state.clone();
        let (mut guard, evidence) = self.hold(&mut state, fact, payload.clone())?;
        if let Some(payload) = &payload {
            state.record_mint(
                payload
                    .introduction()
                    .and_then(|introduced| introduced.mint_id),
                crate::kernel::model_fields::minted_instance_origins(payload),
            );
        }
        state.resources = if let Some(payload) = &payload {
            resources
                .try_compose_with_facts_delaying_normalization(
                    [ResourceFact::own(Resource::Instance(payload.clone()))],
                    assumptions,
                )
                .map_err(|error| {
                    MutexTransitionError::OwnedRefusal(format!(
                        "protected resource conflicts with current ownership: {error}"
                    ))
                })?
        } else {
            resources
        };
        // Acquisition itself forgets nothing (`acquire_payload`).
        super::ProtocolSite::Own.install(&mut state, memory, &[], assumptions);
        if let (Some(payload), Some(definition)) = (&payload, definition) {
            state = state
                .import_acquired_control_authorities(
                    payload,
                    definition,
                    assumptions,
                    acquired_from,
                    &mut guard.populations,
                )
                .map_err(MutexTransitionError::OwnedRefusal)?;
            // As for a control a call returns: a flat authority control's
            // checked body permits observing its populations' counts while
            // folded. Composite resources with child resources or branches
            // expose their authorities when unfolded.
            if definition.matched.is_none()
                && definition.witnesses.is_empty()
                && !definition.has_conditional_body()
                && definition.children.is_empty()
                && definition.resource_parameters.is_empty()
                && definition.contains().iter().any(|spec| {
                    matches!(
                        spec.term(),
                        crate::kernel::ResourceTerm::PopulationAuthority { .. }
                    )
                })
            {
                state = state
                    .with_checked_current_control_wrapper(
                        &ResourceFact::own(Resource::Instance(payload.clone())),
                        definition,
                        assumptions,
                    )
                    .map_err(MutexTransitionError::OwnedRefusal)?;
            }
        }
        Ok((AssumedMutexTransition { state, evidence }, guard))
    }

    fn acquire_payload(
        &self,
        state: &ExecutionState,
        definition: Option<&crate::kernel::CompositeResourceDefinition>,
        output: Option<crate::kernel::InstanceId>,
        acquired_from: Option<crate::kernel::program_point::ProgramPointId>,
        budget: &mut crate::kernel::ExecutionBudget,
    ) -> Result<
        (
            crate::kernel::SymbolicMemory,
            Option<crate::kernel::ResourceInstance>,
        ),
        MutexTransitionError,
    > {
        let Resource::MutexUse(usage) = self.use_fact.resource() else {
            unreachable!()
        };
        let Some(description) = &usage.protected else {
            if output.is_some() {
                return Err("mutex_use has no protected resource type".into());
            }
            return Ok((state.memory().clone(), None));
        };
        // A release forgets everything the thread stops owning
        // (`forget_released_protected_memory`), so this thread holds no
        // observation of the protected memory here and acquisition need not
        // change memory. Its footprint may then depend on memory and reach
        // named children.
        let instance =
            mint_protected_instance(description, definition, output, acquired_from, budget)?;
        Ok((state.memory().clone(), Some(instance)))
    }

    #[cfg(test)]
    pub(super) fn release(
        &self,
        state: &ExecutionState,
        guard: &AssumedMutexGuard,
        assumptions: &PureFactContext,
    ) -> Result<AssumedMutexTransition, MutexTransitionError> {
        self.release_with_payload(
            state,
            guard,
            assumptions,
            None,
            &Arc::default(),
            &mut crate::kernel::ExecutionBudget::beside_live_state(),
            &mut Vec::new(),
        )
    }

    pub(super) fn release_with_payload(
        &self,
        state: &ExecutionState,
        guard: &AssumedMutexGuard,
        assumptions: &PureFactContext,
        selected: Option<crate::kernel::InstanceId>,
        definitions: &Arc<[crate::kernel::CompositeResourceDefinition]>,
        budget: &mut crate::kernel::ExecutionBudget,
        obligations: &mut Vec<crate::kernel::ProofObligation>,
    ) -> Result<AssumedMutexTransition, MutexTransitionError> {
        if guard.protocol != *self {
            return Err(MutexTransitionError::MissingGuard(self.mutex().clone()));
        }
        let borrows = self.borrows(state)?;
        if state
            .resources
            .unique_owned_occurrence_for_fact(&guard.fact)
            .is_none()
        {
            return Err(MutexTransitionError::MissingGuard(self.mutex().clone()));
        }
        let Resource::MutexUse(usage) = self.use_fact.resource() else {
            unreachable!()
        };
        // A guard supplied at a function boundary carries a lifetime hold,
        // never an implicit grant of the protected state. The body can
        // assemble that state from its ordinary inputs before unlocking.
        let restored = if let Some(protected) = &usage.protected {
            let missing = || match &guard.payload {
                Some(acquired) => MutexTransitionError::MissingInvariant(ResourceFact::own(
                    Resource::Instance(acquired.clone()),
                )),
                None => MutexTransitionError::OwnedRefusal(format!(
                    "unlock requires an owned instance of `{}`",
                    protected.family()
                )),
            };
            let current = match selected {
                Some(identity) => state.owned_resource_instance(identity),
                None => {
                    super::implicit_release_instance(state, guard.payload.as_ref(), Some(protected))
                }
            }
            .ok_or_else(missing)?;
            if !protected.matches_instance(current, assumptions) {
                return Err(match missing() {
                    MutexTransitionError::MissingInvariant(required) => {
                        MutexTransitionError::MismatchedInvariant {
                            required,
                            supplied: ResourceFact::own(Resource::Instance(current.clone())),
                        }
                    }
                    other => other,
                });
            }
            Some(ResourceFact::own(Resource::Instance(current.clone())))
        } else {
            if selected.is_some() {
                return Err("mutex_use has no protected resource type".into());
            }
            None
        };
        let (next, evidence) = self.discharge(borrows, guard.hold)?;
        let resources = state
            .resources
            .clone()
            .without_fact_delaying_normalization(&guard.fact, assumptions)
            .ok_or_else(|| MutexTransitionError::MissingGuard(self.mutex().clone()))?;
        let resources = if let Some(restored) = &restored {
            resources
                .without_fact_delaying_normalization(restored, assumptions)
                .ok_or_else(|| MutexTransitionError::MissingInvariant(restored.clone()))?
        } else {
            resources
        };
        let (memory, forgotten) = match &restored {
            Some(released) => forget_released_protected_memory(
                state,
                released,
                &resources,
                definitions,
                assumptions,
                budget,
            )?,
            None => (state.memory().clone(), Vec::new()),
        };
        // A release may coexist with disjoint views. The deposited state
        // must neither carry one of them nor expose its storage for writing.
        if let Some(protected) = &usage.protected
            && (borrows.has_active_memory_borrows()
                || state.borrow_bindings().iter().next().is_some())
        {
            let declaration = definitions
                .binary_search_by(|d| d.name().cmp(protected.family()))
                .ok()
                .map(|index| &definitions[index]);
            if declaration.is_none_or(|d| d.has_a_view || d.nests_a_view)
                || forgotten
                    .iter()
                    .any(crate::kernel::MemoryRange::is_unnamed_footprint)
            {
                return Err("protected mutex release requires returned memory borrows".into());
            }
            for range in &forgotten {
                if let Some(requirement) = borrows.memory_access_requirement(range) {
                    obligations.push(
                        crate::kernel::ProofObligation::verification_condition(requirement)
                            .with_statement_entry_required(true)
                            .with_context("pthread mutex payload write separation"),
                    );
                }
            }
        }
        let before = state;
        let mut state = before.clone();
        state.resources = resources;
        super::ProtocolSite::Own.install(&mut state, memory, &forgotten, assumptions);
        state.borrow_ledger = Some(next);
        for description in &guard.populations {
            let events = Arc::make_mut(&mut state.population_effects)
                .creation
                .as_mut()
                .ok_or("missing creation ledger for returned control")?;
            *events = events.deposit_shared_control(description);
        }
        if let (Some(released), Some(protected)) = (&restored, &usage.protected)
            && let Ok(index) = definitions.binary_search_by(|d| d.name().cmp(protected.family()))
            && definitions[index].may_own_allocation()
        {
            let again = ResourceFact::own(Resource::Instance(mint_protected_instance(
                protected,
                Some(&definitions[index]),
                None,
                state.program_point().id(),
                budget,
            )?));
            state.note_possibly_freed(crate::kernel::functions::blocks_others_may_free(
                (released, before),
                (&again, &state),
                definitions,
                assumptions,
            ));
        }
        Ok(AssumedMutexTransition { state, evidence })
    }

    #[cfg(test)]
    pub(super) fn check_return(&self, state: &ExecutionState) -> Result<(), MutexTransitionError> {
        self.borrows(state)?
            .check_assumed_mutex_use_return(self.usage, self.holder, &state.resources)
            .map_err(|_| MutexTransitionError::MissingUse(self.mutex().clone()))
    }

    fn evidence(
        &self,
        before: &BorrowLedger,
        transition: CheckedBorrowTransition,
        after: &BorrowLedger,
    ) -> Result<CheckedBorrowCallEvidenceSequence, MutexTransitionError> {
        let evidence = CheckedBorrowCallEvidence::runtime_mutex_transition(
            before,
            self.holder,
            transition,
            after,
        )
        .map_err(|_: BorrowRefusal| {
            MutexTransitionError::Refusal("invalid mutex lifetime transition")
        })?;
        Ok(append_checked_borrow_evidence(
            &empty_checked_borrow_evidence_sequence(),
            Some(Arc::new(evidence)),
        ))
    }
}

/// Branch-local receipts, separate from immutable descriptions of entry guards.
/// Removing a visible guard does not remove its receipt or lifetime hold.
#[derive(Clone, Debug)]
pub(in crate::kernel) struct OpaqueMutexAcquisitions {
    pub(super) identity: u64,
    pub(super) receipts: PersistentMap<Address, Arc<AssumedMutexGuard>>,
    storage: Arc<MutexStorageIndex>,
    pub(super) holders: PersistentMap<BorrowParticipantId, usize>,
}

impl OpaqueMutexAcquisitions {
    pub(super) fn insert(state: &mut ExecutionState, guard: AssumedMutexGuard) {
        let mutex = guard.protocol.mutex().clone();
        let holder = guard.protocol.holder;
        let held = match &mut state.opaque_mutex_acquisitions {
            Some(held) => {
                held.identity = fresh_protocol_identity();
                held
            }
            slot => slot.insert(Self {
                identity: fresh_protocol_identity(),
                receipts: PersistentMap::default(),
                storage: Arc::default(),
                holders: PersistentMap::default(),
            }),
        };
        let count = held.holders.get(&holder).copied().unwrap_or(0);
        held.holders.insert(holder, count + 1);
        Arc::make_mut(&mut held.storage)
            .insert(&mutex, crate::kernel::thread_runtime::MUTEX_STORAGE_BYTES);
        held.receipts.insert(mutex, Arc::new(guard));
    }

    pub(super) fn without(
        &self,
        guard: &AssumedMutexGuard,
    ) -> Result<Option<Self>, MutexTransitionError> {
        let mutex = guard.protocol.mutex();
        let receipts = self.receipts.without_key(mutex);
        let holder = guard.protocol.holder;
        let count = self
            .holders
            .get(&holder)
            .copied()
            .ok_or("missing opaque acquisition holder")?;
        let holders = if count == 1 {
            self.holders.without_key(&holder)
        } else {
            self.holders.with_inserted(holder, count - 1)
        };
        Ok((!receipts.is_empty()).then(|| OpaqueMutexAcquisitions {
            identity: fresh_protocol_identity(),
            receipts,
            storage: self.storage.without(mutex),
            holders,
        }))
    }

    pub(in crate::kernel) fn has_local_hold(
        &self,
        participant: Option<BorrowParticipantId>,
    ) -> bool {
        participant.is_none_or(|holder| self.holders.contains_key(&holder))
    }
    pub(super) fn guard_resource(&self, mutex: &Address) -> Option<ResourceFact> {
        self.receipts.get(mutex).map(|guard| guard.fact.clone())
    }
    pub(super) fn acquisition_conflicts(
        &self,
        mutex: &Address,
        assumptions: &PureFactContext,
    ) -> bool {
        let bytes = crate::kernel::thread_runtime::MUTEX_STORAGE_BYTES;
        self.storage
            .conflict(&storage_range(mutex, bytes), assumptions, None)
            .is_some()
    }
}

impl PartialEq for OpaqueMutexAcquisitions {
    fn eq(&self, other: &Self) -> bool {
        self.identity == other.identity
    }
}
impl Eq for OpaqueMutexAcquisitions {}
impl PartialOrd for OpaqueMutexAcquisitions {
    fn partial_cmp(&self, other: &Self) -> Option<CmpOrdering> {
        Some(self.cmp(other))
    }
}
impl Ord for OpaqueMutexAcquisitions {
    fn cmp(&self, other: &Self) -> CmpOrdering {
        self.identity.cmp(&other.identity)
    }
}
impl Hash for OpaqueMutexAcquisitions {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.identity.hash(state);
    }
}

#[cfg(test)]
pub(in crate::kernel) fn opaque_runtime_transition(
    state: &ExecutionState,
    mutex: &Address,
    acquire: bool,
    assumptions: &PureFactContext,
) -> Result<(ExecutionState, CheckedBorrowCallEvidenceSequence), MutexTransitionError> {
    opaque_runtime_transition_with_payload(
        state,
        mutex,
        acquire,
        assumptions,
        None,
        &Arc::default(),
        None,
        &mut crate::kernel::ExecutionBudget::beside_live_state(),
    )
}

#[cfg(test)]
pub(in crate::kernel) fn opaque_runtime_transition_with_payload(
    state: &ExecutionState,
    mutex: &Address,
    acquire: bool,
    assumptions: &PureFactContext,
    definition: Option<&crate::kernel::CompositeResourceDefinition>,
    definitions: &Arc<[crate::kernel::CompositeResourceDefinition]>,
    payload_identity: Option<crate::kernel::InstanceId>,
    budget: &mut crate::kernel::ExecutionBudget,
) -> Result<(ExecutionState, CheckedBorrowCallEvidenceSequence), MutexTransitionError> {
    opaque_runtime_transition_with_selected_use(
        state,
        mutex,
        acquire,
        assumptions,
        definition,
        definitions,
        payload_identity,
        budget,
        None,
        &mut Vec::new(),
    )
}

pub(in crate::kernel) fn opaque_runtime_transition_with_selected_use(
    state: &ExecutionState,
    mutex: &Address,
    acquire: bool,
    assumptions: &PureFactContext,
    definition: Option<&crate::kernel::CompositeResourceDefinition>,
    definitions: &Arc<[crate::kernel::CompositeResourceDefinition]>,
    payload_identity: Option<crate::kernel::InstanceId>,
    budget: &mut crate::kernel::ExecutionBudget,
    selected_use: Option<&ResourceFact>,
    obligations: &mut Vec<crate::kernel::ProofObligation>,
) -> Result<(ExecutionState, CheckedBorrowCallEvidenceSequence), MutexTransitionError> {
    if !state.preserves_mutex_protocols {
        return Err("opaque mutex transitions require preserving use authority".into());
    }
    if acquire {
        let fact = selected_use
            .or_else(|| state.resources.mutex_use_candidate_at(mutex))
            .ok_or_else(|| MutexTransitionError::MissingUse(mutex.clone()))?;
        let Resource::MutexUse(identity) = fact.resource() else {
            unreachable!()
        };
        let usage = identity
            .binding
            .ok_or_else(|| MutexTransitionError::MissingUse(mutex.clone()))?;
        let protocol = AssumedMutexProtocol::bind(state, usage)?;
        if protocol.mutex() != mutex || protocol.use_fact != *fact {
            return Err(MutexTransitionError::MissingUse(mutex.clone()));
        }
        if let Some(error) = super::acquisition_availability_refusal(state, mutex, assumptions) {
            return Err(error);
        }
        if let Some(ledger) = &state.mutex_ledger {
            ledger.check_use_acquisition(fact)?;
        }
        let (mut transition, guard) = protocol.acquire_with_payload(
            state,
            assumptions,
            definition,
            payload_identity,
            budget,
        )?;
        OpaqueMutexAcquisitions::insert(&mut transition.state, guard);
        Ok((transition.state, transition.evidence))
    } else {
        let held = state
            .opaque_mutex_acquisitions
            .as_ref()
            .ok_or_else(|| MutexTransitionError::MissingGuard(mutex.clone()))?;
        let guard = held
            .receipts
            .get(mutex)
            .ok_or_else(|| MutexTransitionError::MissingGuard(mutex.clone()))?;
        if selected_use.is_some_and(|selected| selected != &guard.protocol.use_fact) {
            return Err("guard lifetime belongs to a different selected mutex_use".into());
        }
        let mut transition = guard.protocol.release_with_payload(
            state,
            guard,
            assumptions,
            payload_identity,
            definitions,
            budget,
            obligations,
        )?;
        transition.state.opaque_mutex_acquisitions = held.without(guard)?;
        Ok((transition.state, transition.evidence))
    }
}

/// A fresh instance of the protected resource with arbitrary fields, as an
/// acquisition hands it out, minted at the point the lock starts from,
/// `acquired_from`. SymbolicMemory is not changed here.
pub(super) fn mint_protected_instance(
    description: &crate::kernel::ResourceDescription,
    definition: Option<&crate::kernel::CompositeResourceDefinition>,
    output: Option<crate::kernel::InstanceId>,
    acquired_from: Option<crate::kernel::program_point::ProgramPointId>,
    budget: &mut crate::kernel::ExecutionBudget,
) -> Result<crate::kernel::ResourceInstance, MutexTransitionError> {
    use crate::kernel::{ResourceInstance, functions::ModelFieldMintSite, model_fields::ModelMint};
    let definition =
        definition.ok_or("protected mutex acquisition requires its resource declaration")?;
    if definition.name() != description.family()
        || definition.instance_field_schema() != Some(description.schema())
        || definition.recursive
        || definition.matched.is_some()
        || definition.has_conditional_body()
        || !definition.witnesses.is_empty()
        || !definition.resource_parameters().is_empty()
        || !description.resource_arguments().is_empty()
    {
        return Err("protected mutex acquisition requires an unconditional resource".into());
    }
    let identity = match output {
        Some(identity) => identity,
        None => crate::kernel::InstanceId::from_variable(
            budget
                .allocate_kernel_variable()
                .map_err(|_| "protected resource identity allocation exceeded its budget")?,
        ),
    };
    let site = ModelFieldMintSite {
        identity,
        minted_by: &ModelMint::MutexAcquisition,
        minted_at: acquired_from,
        mint_id: crate::kernel::model_fields::MintId::next(),
    };
    // The path that installs the instance records these origins from the
    // introduction it carries (`minted_instance_origins`).
    let (fields, _) = crate::kernel::functions::arbitrary_resource_instance_fields(
        description.schema(),
        site,
        budget,
    )
    .map_err(|_| "protected resource model allocation exceeded its budget")?;
    let introduction = site.introduction();
    Ok(ResourceInstance::new(
        identity,
        description.family().into(),
        description.arguments().clone(),
        description.schema().clone(),
        fields,
    )
    .ok_or("protected mutex type requires an exclusive resource")?
    .introduced(introduction))
}

/// SymbolicMemory after a thread releases `released` to its mutex. Other threads may
/// change that memory before this one acquires it again, so every
/// observation inside its footprint goes. The footprint is derived here,
/// while the thread still owns the resource and its memory names the
/// footprint exactly, rather than at the next acquisition, when the cached
/// values that would name it may be stale. Because every release forgets
/// this way, acquisition itself changes no memory.
///
/// A footprint the derivation cannot name forgets every cell the thread does
/// not keep owning in `residual`.
/// Returns both the updated memory and the release footprint at entry.
fn forget_released_protected_memory(
    state: &ExecutionState,
    released: &ResourceFact,
    residual: &crate::kernel::ResourceContext,
    definitions: &Arc<[crate::kernel::CompositeResourceDefinition]>,
    assumptions: &PureFactContext,
    budget: &mut crate::kernel::ExecutionBudget,
) -> Result<
    (
        crate::kernel::SymbolicMemory,
        Vec<crate::kernel::MemoryRange>,
    ),
    MutexTransitionError,
> {
    let ranges = crate::kernel::functions::checked_owned_memory_ranges(
        released,
        definitions,
        state,
        assumptions,
    )
    .ok_or("protected mutex resource has no checked memory footprint")?;
    if ranges.is_empty() {
        return Ok((state.memory().clone(), ranges));
    }
    let kept = ranges
        .iter()
        .any(crate::kernel::MemoryRange::is_unnamed_footprint)
        .then(|| {
            crate::kernel::functions::call_kept_ownership(
                &state.owners_kept_outside_open_members(residual, assumptions),
                definitions,
                assumptions,
            )
        });
    let variable = budget
        .allocate_kernel_variable()
        .map_err(|_| "protected memory release exceeded its budget")?;
    let memory = crate::kernel::functions::without_given_written_records(
        state.memory().clone().with_call_memory_havoc(
            variable,
            &ranges,
            assumptions,
            kept.as_ref(),
        ),
        released,
        &ranges,
        kept.as_ref(),
        definitions,
        assumptions,
    );
    Ok((memory, ranges))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{MutexUseIdentity, ResourceContext, Variable};

    fn input() -> (ExecutionState, AssumedMutexProtocol) {
        let mutex = Address::symbolic(Variable(765));
        let description = ResourceFact::own(Resource::MutexUse(MutexUseIdentity {
            protected: None,
            binding: None,
            initialization: None,
            mutex: mutex.clone(),
        }));
        let resources = ResourceContext::new().unchecked_with_fact(description.clone());
        let (support, _) = resources
            .unique_owned_occurrence_for_fact(&description)
            .unwrap();
        let ledger = BorrowLedger::new();
        let holder = ledger.fresh_participant().unwrap();
        let (ledger, root) = ledger
            .borrowed_mutex_use_input(holder, support, mutex)
            .unwrap();
        let fact = ledger.mutex_use_resource(root.usage, holder).unwrap();
        let mut state = ExecutionState::new();
        state.preserves_mutex_protocols = true;
        state.borrow_ledger = Some(ledger);
        state.borrow_participant = Some(holder);
        state.resources = ResourceContext::new().unchecked_with_fact(fact);
        let protocol = AssumedMutexProtocol::bind(&state, root.usage).unwrap();
        (state, protocol)
    }

    fn typed_input() -> (
        ExecutionState,
        AssumedMutexProtocol,
        crate::kernel::CompositeResourceDefinition,
    ) {
        use crate::kernel::*;
        let schema = ResourceFieldSchema::new(vec![(
            "value".into(),
            ResourceFieldType::Program(ProgramType::Int32),
        )])
        .unwrap();
        let mutex = Address::symbolic(Variable(765));
        let description = ResourceDescription::new(
            "counter_state".into(),
            vec![ProgramValue::pointer(mutex.clone()).into()].into(),
            schema.clone(),
        );
        let fact = ResourceFact::own(Resource::MutexUse(MutexUseIdentity {
            protected: Some(description.clone()),
            binding: None,
            initialization: None,
            mutex: mutex.clone(),
        }));
        let resources = ResourceContext::new().unchecked_with_fact(fact.clone());
        let (support, _) = resources.unique_owned_occurrence_for_fact(&fact).unwrap();
        let ledger = BorrowLedger::new();
        let holder = ledger.fresh_participant().unwrap();
        let (ledger, root) = ledger
            .borrowed_mutex_use_input_with_protected(holder, support, mutex, Some(description))
            .unwrap();
        let fact = ledger.mutex_use_resource(root.usage, holder).unwrap();
        let mut state = ExecutionState::new();
        state.preserves_mutex_protocols = true;
        state.borrow_participant = Some(holder);
        state.resources = ResourceContext::new().unchecked_with_fact(fact);
        state.borrow_ledger = Some(ledger);
        let protocol = AssumedMutexProtocol::bind(&state, root.usage).unwrap();
        let definition = CompositeResourceDefinition::new(
            "counter_state",
            vec![ProgramParameter::new("p", ProgramType::Int32.ptr())],
            None,
            false,
            vec![],
            vec![],
        )
        .with_instance_schema(Some(schema));
        (state, protocol, definition)
    }

    #[test]
    fn typed_acquisition_refreshes_fields_and_release_requires_owned_same_type() {
        let (state, protocol, definition) = typed_input();
        let assumptions = PureFactContext::new();
        let mut budget = crate::kernel::ExecutionBudget::new();
        let (first, guard) = protocol
            .acquire_with_payload(
                &state,
                &assumptions,
                Some(&definition),
                Some(crate::kernel::InstanceId::from_variable(Variable(810))),
                &mut budget,
            )
            .unwrap();
        let payload = guard.payload.as_ref().unwrap();
        assert!(
            first
                .state
                .resources
                .owned_instance(payload.identity())
                .is_some()
        );
        let mut missing = first.state.clone();
        missing.resources = missing
            .resources
            .without_fact_delaying_normalization(
                &ResourceFact::own(Resource::Instance(payload.clone())),
                &assumptions,
            )
            .unwrap();
        assert!(protocol.release(&missing, &guard, &assumptions).is_err());
        let replacement = crate::kernel::ResourceInstance::new(
            crate::kernel::InstanceId::from_variable(Variable(812)),
            payload.name().into(),
            payload.arguments().to_vec().into(),
            payload.schema().clone(),
            payload.fields().to_vec().into(),
        )
        .unwrap();
        let mut replaced = missing.clone();
        replaced.resources = replaced
            .resources
            .unchecked_with_fact(ResourceFact::own(Resource::Instance(replacement.clone())));
        let restored = protocol
            .release_with_payload(
                &replaced,
                &guard,
                &assumptions,
                Some(replacement.identity()),
                &[definition.clone()].into(),
                &mut budget,
                &mut Vec::new(),
            )
            .unwrap();
        assert!(
            restored
                .state
                .resources
                .owned_instance(replacement.identity())
                .is_none()
        );
        let wrong = crate::kernel::ResourceInstance::new(
            crate::kernel::InstanceId::from_variable(Variable(813)),
            "different_type".into(),
            payload.arguments().to_vec().into(),
            payload.schema().clone(),
            payload.fields().to_vec().into(),
        )
        .unwrap();
        let mut wrong_state = missing.clone();
        wrong_state.resources = wrong_state
            .resources
            .unchecked_with_fact(ResourceFact::own(Resource::Instance(wrong.clone())));
        assert!(
            protocol
                .release_with_payload(
                    &wrong_state,
                    &guard,
                    &assumptions,
                    Some(wrong.identity()),
                    &[definition.clone()].into(),
                    &mut budget,
                    &mut Vec::new(),
                )
                .is_err()
        );
        let released = protocol
            .release_with_payload(
                &first.state,
                &guard,
                &assumptions,
                None,
                &[definition.clone()].into(),
                &mut budget,
                &mut Vec::new(),
            )
            .unwrap();
        assert!(
            released
                .state
                .resources
                .owned_instance(payload.identity())
                .is_none()
        );
        let (_, second) = protocol
            .acquire_with_payload(
                &released.state,
                &assumptions,
                Some(&definition),
                Some(crate::kernel::InstanceId::from_variable(Variable(811))),
                &mut budget,
            )
            .unwrap();
        assert_ne!(payload.fields(), second.payload.unwrap().fields());
    }

    #[test]
    fn abstract_protocol_requires_actual_rooted_input_and_grants_no_payload_or_owner() {
        let (state, protocol) = input();
        assert_eq!(state.resources.facts().len(), 1);
        assert!(state.mutex_ledger.is_none());
        assert!(
            !state
                .resources
                .satisfies_fact(&protocol.lifetime, &PureFactContext::new())
        );
        let mut missing = state.clone();
        missing.resources = ResourceContext::new();
        assert!(AssumedMutexProtocol::bind(&missing, protocol.usage).is_err());
        assert!(protocol.acquire(&missing, &PureFactContext::new()).is_err());
        let mut concrete = state.clone();
        concrete.preserves_mutex_protocols = false;
        assert!(AssumedMutexProtocol::bind(&concrete, protocol.usage).is_err());
        let mut wrong = state.clone();
        wrong.borrow_participant = Some(
            state
                .borrow_ledger
                .as_ref()
                .unwrap()
                .fresh_participant()
                .unwrap(),
        );
        assert!(protocol.acquire(&wrong, &PureFactContext::new()).is_err());
        let (_, other) = input();
        assert!(other.acquire(&state, &PureFactContext::new()).is_err());
        // The ordinary C runtime entry remains frozen.
        assert!(
            MutexContext::new(state)
                .acquire_current(protocol.mutex(), &PureFactContext::new())
                .is_err()
        );
    }

    #[test]
    fn abstract_acquire_release_preserves_opaque_payload_and_retains_checked_evidence() {
        let assumptions = PureFactContext::new();
        let (state, protocol) = input();
        let (held, guard) = protocol.acquire(&state, &assumptions).unwrap();
        assert_eq!(held.state.memory(), state.memory());
        assert!(held.state.mutex_ledger.is_none());
        assert_eq!(held.state.resources.facts().len(), 2);
        assert!(
            held.state
                .resources
                .satisfies_fact(&guard.fact, &assumptions)
        );
        assert!(
            held.state
                .resources
                .satisfies_fact(&protocol.use_fact, &assumptions)
        );
        assert!(
            !held
                .state
                .resources
                .satisfies_fact(&protocol.lifetime, &assumptions)
        );
        assert!(protocol.check_return(&held.state).is_err());
        assert!(protocol.acquire(&held.state, &assumptions).is_err());
        let released = protocol.release(&held.state, &guard, &assumptions).unwrap();
        assert_eq!(released.state.memory(), state.memory());
        assert!(protocol.check_return(&released.state).is_ok());
        assert_eq!(released.state.resources.facts(), state.resources.facts());
        let evidence = crate::kernel::borrows::concat_checked_borrow_evidence(
            &held.evidence,
            &released.evidence,
        );
        assert_eq!(evidence.len(), 2);
        assert!(evidence.is_valid());
        assert_eq!(
            evidence.recovered_ledger_for(
                state.borrow_ledger.as_ref().unwrap(),
                protocol.holder,
                false
            ),
            released.state.borrow_ledger
        );
        let (again, next_guard) = protocol.acquire(&released.state, &assumptions).unwrap();
        assert_ne!(guard.fact, next_guard.fact);
        assert!(
            protocol
                .release(&again.state, &guard, &assumptions)
                .is_err()
        );
        assert!(
            protocol
                .release(&again.state, &next_guard, &assumptions)
                .is_ok()
        );
    }

    #[test]
    fn hidden_guard_and_wrong_receipts_cannot_end_the_lifetime_hold() {
        let assumptions = PureFactContext::new();
        let (state, protocol) = input();
        let (held, mut guard) = protocol.acquire(&state, &assumptions).unwrap();
        let mut hidden = held.state.clone();
        hidden.resources = hidden
            .resources
            .without_fact(&guard.fact, &assumptions)
            .unwrap();
        assert!(protocol.acquire(&hidden, &assumptions).is_err());
        assert!(protocol.release(&hidden, &guard, &assumptions).is_err());
        assert!(protocol.check_return(&hidden).is_err());
        let (other_state, other) = input();
        let (_, other_guard) = other.acquire(&other_state, &assumptions).unwrap();
        assert!(
            protocol
                .release(&held.state, &other_guard, &assumptions)
                .is_err()
        );
        // Even a hostile receipt retaining the correct guard atom cannot
        // substitute another borrow's hold and release its lifetime early.
        guard.hold = other_guard.hold;
        assert!(protocol.release(&held.state, &guard, &assumptions).is_err());
    }

    #[test]
    fn release_cannot_substitute_a_different_scope_hold_in_the_same_ledger() {
        let assumptions = PureFactContext::new();
        let (mut state, first) = input();
        let marker = ResourceFact::own(Resource::Token {
            name: "second input".into(),
            arguments: vec![].into(),
        });
        let resources = ResourceContext::new().unchecked_with_fact(marker.clone());
        let (support, _) = resources.unique_owned_occurrence_for_fact(&marker).unwrap();
        let (ledger, root) = state
            .borrow_ledger
            .as_ref()
            .unwrap()
            .borrowed_mutex_use_input(first.holder, support, Address::symbolic(Variable(766)))
            .unwrap();
        let second_fact = ledger.mutex_use_resource(root.usage, first.holder).unwrap();
        state.resources = state.resources.unchecked_with_fact(second_fact);
        state.borrow_ledger = Some(ledger);
        let second = AssumedMutexProtocol::bind(&state, root.usage).unwrap();
        let (held_first, mut first_guard) = first.acquire(&state, &assumptions).unwrap();
        let (held_both, second_guard) = second.acquire(&held_first.state, &assumptions).unwrap();
        let correct_hold = first_guard.hold;
        first_guard.hold = second_guard.hold;
        assert!(
            first
                .release(&held_both.state, &first_guard, &assumptions)
                .is_err()
        );
        assert!(second.check_return(&held_both.state).is_err());
        first_guard.hold = correct_hold;
        let released_first = first
            .release(&held_both.state, &first_guard, &assumptions)
            .unwrap();
        let released_both = second
            .release(&released_first.state, &second_guard, &assumptions)
            .unwrap();
        first.check_return(&released_both.state).unwrap();
        second.check_return(&released_both.state).unwrap();
    }

    #[test]
    fn opaque_runtime_balanced_transition_retains_receipt_hold_and_evidence() {
        let assumptions = PureFactContext::new();
        let (state, protocol) = input();
        let mutex = protocol.mutex();
        let (held, acquired) =
            opaque_runtime_transition(&state, mutex, true, &assumptions).unwrap();
        let receipt = held
            .opaque_mutex_acquisitions
            .as_ref()
            .unwrap()
            .guard_resource(mutex)
            .unwrap();
        assert!(held.resources.satisfies_fact(&receipt, &assumptions));
        assert!(protocol.check_return(&held).is_err());
        assert_eq!(held.memory(), state.memory());
        let (released, returned) =
            opaque_runtime_transition(&held, mutex, false, &assumptions).unwrap();
        assert!(released.opaque_mutex_acquisitions.is_none());
        assert!(protocol.check_return(&released).is_ok());
        assert_eq!(released.resources.facts(), state.resources.facts());
        assert_eq!(released.memory(), state.memory());
        let evidence = crate::kernel::borrows::concat_checked_borrow_evidence(&acquired, &returned);
        assert_eq!(evidence.len(), 2);
        assert!(evidence.is_valid());
        assert_eq!(
            evidence.recovered_ledger_for(
                state.borrow_ledger.as_ref().unwrap(),
                protocol.holder,
                false
            ),
            released.borrow_ledger
        );
    }

    #[test]
    fn opaque_runtime_hidden_guard_does_not_release_its_lifetime_hold() {
        let assumptions = PureFactContext::new();
        let (state, protocol) = input();
        let mutex = protocol.mutex();
        let (held, _) = opaque_runtime_transition(&state, mutex, true, &assumptions).unwrap();
        let receipt = held
            .opaque_mutex_acquisitions
            .as_ref()
            .unwrap()
            .guard_resource(mutex)
            .unwrap();
        let mut hidden = held.clone();
        hidden.resources = hidden
            .resources
            .without_fact(&receipt, &assumptions)
            .unwrap();
        assert!(opaque_runtime_transition(&hidden, mutex, false, &assumptions).is_err());
        assert!(opaque_runtime_transition(&hidden, mutex, true, &assumptions).is_err());
        assert!(protocol.check_return(&hidden).is_err());
    }

    #[test]
    fn opaque_runtime_rejects_duplicate_lock_and_wrong_mutex_unlock() {
        let assumptions = PureFactContext::new();
        let (state, protocol) = input();
        let mutex = protocol.mutex();
        let (held, _) = opaque_runtime_transition(&state, mutex, true, &assumptions).unwrap();
        assert!(opaque_runtime_transition(&held, mutex, true, &assumptions).is_err());
        let wrong = Address::symbolic(Variable(766));
        assert!(opaque_runtime_transition(&held, &wrong, false, &assumptions).is_err());
        assert!(protocol.check_return(&held).is_err());
        let (released, _) = opaque_runtime_transition(&held, mutex, false, &assumptions).unwrap();
        assert!(protocol.check_return(&released).is_ok());
    }

    #[test]
    fn opaque_runtime_stale_receipt_cannot_release_a_later_acquisition() {
        let assumptions = PureFactContext::new();
        let (state, protocol) = input();
        let mutex = protocol.mutex();
        let (first, _) = opaque_runtime_transition(&state, mutex, true, &assumptions).unwrap();
        let old = first
            .opaque_mutex_acquisitions
            .as_ref()
            .unwrap()
            .receipts
            .get(mutex)
            .unwrap()
            .clone();
        let (between, _) = opaque_runtime_transition(&first, mutex, false, &assumptions).unwrap();
        let (second, _) = opaque_runtime_transition(&between, mutex, true, &assumptions).unwrap();
        let current = second
            .opaque_mutex_acquisitions
            .as_ref()
            .unwrap()
            .guard_resource(mutex)
            .unwrap();
        assert_ne!(old.fact, current);
        let mut stale = second.clone();
        let held = stale.opaque_mutex_acquisitions.as_mut().unwrap();
        held.receipts = held.receipts.with_inserted(mutex.clone(), old);
        assert!(opaque_runtime_transition(&stale, mutex, false, &assumptions).is_err());
        assert!(protocol.check_return(&stale).is_err());
        let (released, _) = opaque_runtime_transition(&second, mutex, false, &assumptions).unwrap();
        assert!(protocol.check_return(&released).is_ok());
    }

    #[test]
    fn opaque_runtime_void_fallthrough_rejects_an_outstanding_local_acquisition() {
        use crate::kernel::functions::{ResourceTransitionPurpose, contract_exit_outcome};
        use crate::kernel::{
            ExecutionBudget, FunctionOutcome, ProgramStatement, ProgramType, RuntimeError,
            StatementOutcome, program_function,
        };

        let assumptions = PureFactContext::new();
        let (state, protocol) = input();
        let (held, _) =
            opaque_runtime_transition(&state, protocol.mutex(), true, &assumptions).unwrap();
        let (released, _) =
            opaque_runtime_transition(&held, protocol.mutex(), false, &assumptions).unwrap();
        let function = program_function(
            ProgramType::Void,
            "fallthrough",
            vec![],
            ProgramStatement::Skip,
        );
        for (exit, outstanding) in [(held, true), (released, false)] {
            let (outcome, _, _) = contract_exit_outcome(
                &state,
                &function,
                &[],
                StatementOutcome::Normal(Box::new(exit)),
                vec![],
                &assumptions,
                &mut ExecutionBudget::default(),
                ResourceTransitionPurpose::FunctionBoundary,
            )
            .expect("bounded exit")
            .expect("exit outcome");
            if outstanding {
                assert!(matches!(outcome, FunctionOutcome::RuntimeError(
                    RuntimeError::FunctionContract(ref message)
                ) if message.contains("cannot return with a held mutex")));
            } else {
                assert!(matches!(outcome, FunctionOutcome::Return { .. }));
            }
        }
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/kernel/mutexes/assumed_protocol/tests.rs");
    }
}
