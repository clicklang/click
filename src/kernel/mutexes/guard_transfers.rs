//! Lifetime dependencies of ordinary mutex_guard clauses.
//!
//! Guard ownership travels in the checked input and output partitions.
//! This module keeps its acquisition and the hold on the selected share in
//! step with that transfer. It never selects or transfers a payload clause.

use super::assumed_protocol::AssumedMutexProtocol;
use super::*;
use crate::kernel::borrows::{
    CheckedBorrowCallEvidenceSequence, concat_checked_borrow_evidence,
    empty_checked_borrow_evidence_sequence,
};
use crate::kernel::{
    ExecutionBudget, FunctionContractInterface, MemoryRange, ResourceFamily, ResourceSpec,
    RuntimeError,
};
use std::collections::BTreeMap;

#[derive(Clone, Debug)]
pub(super) struct GuardOutput {
    protocol: AssumedMutexProtocol,
    /// Consuming and producing a guard requires a new acquisition.
    consumed: Option<ResourceFact>,
    /// For an indirect output, ordinary postcondition checking establishes
    /// ownership of the containing clause. Its guard is not a second atom.
    packaged: bool,
}

/// An independently verified body starts with a hold for each consumed
/// guard. Preserved guard inputs stay opaque and cannot be unlocked.
pub(in crate::kernel) fn root_use(
    state: &mut ExecutionState,
    access: &ResourceFact,
    consumed: Option<&ResourceSpec>,
    produced: Option<&ResourceSpec>,
) -> Result<(), MutexTransitionError> {
    let Resource::MutexUse(identity) = access.resource() else {
        return Err("mutex_guard requires a rooted mutex_use".into());
    };
    let mutex = &identity.mutex;
    let usage = identity
        .binding
        .ok_or_else(|| MutexTransitionError::MissingUse(mutex.clone()))?;
    let protocol = AssumedMutexProtocol::bind(state, usage)?;
    let inputs = state
        .mutex_input_reservations
        .get_or_insert_with(MutexInputReservations::empty);
    inputs.identity = fresh_protocol_identity();
    let guard = if let Some(clause) = consumed {
        let missing = || MutexTransitionError::MissingGuard(mutex.clone());
        let guard = if clause.family() == ResourceFamily::MutexGuard {
            inputs.guards.get(mutex).cloned().ok_or_else(missing)?
        } else {
            // The package is already a premise. Its guard storage was
            // projected at entry, but it has no separately owned atom.
            // Root the receipt now, so opening the package exposes exactly
            // this acquisition, including after an intervening call.
            if inputs.guard_storage.bytes(mutex).is_none()
                || inputs.guards.contains_key(mutex)
                || clause
                    .instance_identity()
                    .is_some_and(|id| state.resources.owned_instance(id).is_none())
            {
                return Err(missing());
            }
            fresh_assumed_guard(mutex)?
        };
        inputs.guards = inputs.guards.without_key(mutex);
        inputs.guard_storage = inputs.guard_storage.without(mutex);
        Some(guard)
    } else {
        None
    };
    if let Some(clause) = produced
        && Arc::make_mut(&mut inputs.exports)
            .insert(
                mutex.clone(),
                GuardOutput {
                    protocol: protocol.clone(),
                    consumed: guard.clone(),
                    packaged: clause.family() != ResourceFamily::MutexGuard,
                },
            )
            .is_some()
    {
        return Err("a guard output needs its own use permission".into());
    }
    if let Some(guard) = guard {
        let (receipt, _) = protocol.hold(state, guard, None)?;
        OpaqueMutexAcquisitions::insert(state, receipt);
    }
    Ok(())
}

/// The holder count excludes any extra live receipt, including a hidden
/// guard. Visit only this function's declared outputs, keyed by mutex.
pub(in crate::kernel) fn permits_return(state: &ExecutionState) -> bool {
    let (Some(inputs), Some(held), Some(holder), Some(borrows)) = (
        &state.mutex_input_reservations,
        &state.opaque_mutex_acquisitions,
        state.borrow_participant,
        state.borrow_ledger(),
    ) else {
        return false;
    };
    held.holders.get(&holder) == Some(&inputs.exports.len())
        && inputs.exports.iter().all(|(mutex, output)| {
            let Some(receipt) = held.receipts.get(mutex) else {
                return false;
            };
            receipt.protocol == output.protocol
                && receipt.protocol.holder == holder
                && output.consumed.as_ref() != Some(&receipt.fact)
                && (output.packaged || state.resources.holds_unique_owned_fact(&receipt.fact))
                && borrows
                    .check_mutex_use_return_with_guard(
                        receipt.protocol.usage,
                        holder,
                        &state.resources,
                        Some(receipt.hold),
                    )
                    .is_ok()
        })
}

/// The ordinary return check establishes the actual guard outputs. Their
/// lifetime obligations must come from this entry, even if another proof
/// happens to use exactly the same mutex addresses.
pub(in crate::kernel) fn check_return(
    entry: &ExecutionState,
    returned: &ExecutionState,
    interface: &FunctionContractInterface,
) -> Result<(), RuntimeError> {
    let guards = &interface.resource_transfer_rule.guards;
    if guards.by_use.is_empty() {
        return Ok(());
    }
    let expected = guards.output_count;
    let holds = returned
        .opaque_mutex_acquisitions
        .as_ref()
        .is_some_and(|held| held.has_local_hold(returned.borrow_participant));
    if entry.mutex_input_reservations != returned.mutex_input_reservations
        || entry
            .mutex_input_reservations
            .as_ref()
            .is_none_or(|inputs| inputs.exports.len() != expected)
        || holds != (expected != 0)
        || (holds && !permits_return(returned))
    {
        return Err(RuntimeError::FunctionContract(
            "a returned mutex_guard must own a new acquisition on its input mutex_use".into(),
        ));
    }
    Ok(())
}

pub(in crate::kernel) fn exports_use(
    state: &ExecutionState,
    binding: MutexUseBinding,
    mutex: &Address,
) -> bool {
    state
        .mutex_input_reservations
        .as_ref()
        .and_then(|inputs| inputs.exports.get(mutex))
        .is_some_and(|output| output.protocol.usage == binding)
}

/// Authenticate a call's selected occurrence before the ordinary partition
/// reserves it. A declaration's stronger type is never evidence of that type.
fn check_call_access(
    state: &ExecutionState,
    source: &ResourceFact,
    required: &crate::kernel::MutexUseIdentity,
    typed: bool,
    assumptions: &PureFactContext,
) -> Result<(), MutexTransitionError> {
    if state
        .resources
        .unique_owned_occurrence_for_fact(source)
        .is_none()
    {
        return Err(MutexTransitionError::MissingUse(required.mutex.clone()));
    }
    let (mutex, initialization, declared_type) = match source.resource() {
        Resource::MutexLive(live) => (&live.mutex, live.epoch, None),
        Resource::MutexUse(usage) => {
            let holder = state
                .borrow_participant
                .ok_or("missing mutex use participant")?;
            let borrows = state
                .borrow_ledger
                .as_ref()
                .ok_or("missing mutex use borrow")?;
            let binding = usage.binding.ok_or("missing rooted mutex use authority")?;
            if borrows.mutex_use_resource(binding, holder).ok().as_ref() != Some(source) {
                return Err(MutexTransitionError::MissingUse(required.mutex.clone()));
            }
            (&usage.mutex, usage.initialization, usage.protected.as_ref())
        }
        _ => return Err(MutexTransitionError::MissingUse(required.mutex.clone())),
    };
    if mutex != &required.mutex
        || initialization.is_none()
        || required
            .initialization
            .is_some_and(|epoch| Some(epoch) != initialization)
    {
        return Err(MutexTransitionError::MissingUse(required.mutex.clone()));
    }
    let actual = if let Some(ledger) = &state.mutex_ledger {
        let entry = ledger
            .get(mutex)
            .ok_or(MutexTransitionError::NotInitialized)?;
        if initialization != Some(entry.initialization().0.0) {
            return Err(MutexTransitionError::MissingUse(mutex.clone()));
        }
        // A low-level escrow without a declaration has no type under
        // which a verified call could promise to replace it.
        if entry.interface().is_none()
            && matches!(
                entry,
                MutexEntry::Unlocked {
                    invariant: Some(_),
                    ..
                } | MutexEntry::Locked {
                    invariant: Some(_),
                    ..
                }
            )
        {
            return Err(
                "transferring a guard for a protected mutex requires its payload type".into(),
            );
        }
        entry.interface().map(|interface| interface.description())
    } else if state.preserves_mutex_protocols {
        declared_type
    } else {
        return Err(MutexTransitionError::NotInitialized);
    };
    if typed {
        if !required
            .protected
            .as_ref()
            .zip(actual)
            .is_some_and(|(expected, actual)| expected.matches_description(actual, assumptions))
        {
            return Err(MutexTransitionError::MissingUse(mutex.clone()));
        }
    } else if actual.is_some() {
        return Err("transferring a guard for a protected mutex requires its payload type".into());
    }
    Ok(())
}

/// The caller-side changes that accompany the ordinary ownership
/// partition. Commit them only on the successful call path. In particular
/// the call's other loans start *after* the changes to lifetime holds.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::kernel) struct GuardCall {
    pub(in crate::kernel) storage: BTreeMap<usize, Arc<MemoryRange>>,
    pub(in crate::kernel) borrows: Option<BorrowLedger>,
    pub(in crate::kernel) evidence: CheckedBorrowCallEvidenceSequence,
    ledger: Option<MutexLedger>,
    held: Option<OpaqueMutexAcquisitions>,
    exposed: Vec<(Address, ResourceFact)>,
    deposited: Vec<crate::kernel::ResourceInstance>,
}

impl GuardCall {
    pub(in crate::kernel) fn prepare(
        caller: &ExecutionState,
        interface: &FunctionContractInterface,
        checked: &mut [crate::kernel::functions::CheckedResourceFact],
        mut required: crate::kernel::ResourceContext,
        assumptions: &PureFactContext,
        budget: &mut ExecutionBudget,
    ) -> Result<(Arc<Self>, crate::kernel::ResourceContext), RuntimeError> {
        let transfers = &interface.resource_transfer_rule.guards.by_use;
        let mut state = caller.clone();
        let mut storage = BTreeMap::new();
        let mut exposed = Vec::new();
        let mut deposited = Vec::new();
        let mut evidence = empty_checked_borrow_evidence_sequence();
        let mut outputs = Vec::new();
        // Preserve ordinary binder continuation for an unnamed subsequent
        // destroy or lock. This is only a name for an internal deposit. No
        // input has to match it and no earlier observation travels with it.
        let mut names = BTreeMap::new();
        let mut positions = vec![None; interface.resource_requires().len()];
        for (position, input) in checked.iter().enumerate() {
            if let Some(index) = input.section_index {
                positions[index] = Some(position);
            }
            if !caller.preserves_mutex_protocols
                && input.role == crate::kernel::ResourceTransferRole::Consume
                && let Resource::Instance(instance) = input.fact.resource()
            {
                names
                    .entry(crate::kernel::ResourceDescription::from_instance(instance))
                    .and_modify(|name| *name = None)
                    .or_insert(Some(instance.identity()));
            }
        }
        let input = |index: usize| {
            positions[index].ok_or_else(|| {
                RuntimeError::FunctionContract(
                    "mutex_guard requires an active mutex_use input".into(),
                )
            })
        };
        for (&access, transfer) in transfers {
            crate::instrumentation::record_deterministic_work(1);
            let position = input(access)?;
            let use_input = &checked[position];
            let Resource::MutexUse(usage) = use_input.fact.resource() else {
                unreachable!("guard dependency names a use input")
            };
            let mutex = &usage.mutex;
            let source = use_input
                .selected_mutex_source
                .as_ref()
                .map(|selection| &selection.1)
                .or_else(|| caller.resources.mutex_use_candidate_at(mutex))
                .or_else(|| caller.resources.mutex_live_at(mutex))
                .ok_or_else(|| RuntimeError::MissingMutexUse {
                    mutex: mutex.clone(),
                })?;
            // Evaluating a unary clause may retain the selected share's
            // type. Only an actual typed (or instantiated) input authorizes
            // transferring a guard for that type.
            let typed = matches!(
                interface.resource_requires()[access].term(),
                crate::kernel::ResourceTerm::MutexUse {
                    protected: Some(_),
                    ..
                }
            );
            check_call_access(caller, source, usage, typed, assumptions)
                .map_err(|error| error.into_runtime_error(mutex))?;
            storage.insert(
                access,
                use_input.mutex_storage.clone().ok_or_else(|| {
                    RuntimeError::FunctionContract(
                        "mutex write has no checked storage extent".into(),
                    )
                })?,
            );
            if let Some(index) = transfer.consumed {
                let owner = &checked[input(index)?].fact;
                // The call needs the declared owner. A guard still in the
                // open cannot stand in for a missing package.
                if !state.resources.holds_unique_owned_fact(owner) {
                    return Err(match owner.resource() {
                        Resource::MutexGuard(_) => RuntimeError::MissingMutexGuard {
                            mutex: mutex.clone(),
                        },
                        _ => RuntimeError::MissingResource {
                            resource: Box::new(owner.clone()),
                        },
                    });
                }
                let (next, step, deposit) =
                    consume(&state, source, mutex, owner, interface, &mut names, budget)
                        .map_err(|error| error.into_runtime_error(mutex))?;
                state = next;
                evidence = concat_checked_borrow_evidence(&evidence, &step);
                deposited.extend(deposit);
            }
            if transfer.produced.is_some() {
                outputs.push((mutex.clone(), source.clone(), transfer.consumed.is_some()));
            }
            // Move the selected owner through the normal borrowed-input
            // partition. In particular, a lifetime lent as a use comes back
            // as that lifetime. Other uses still get ordinary reborrows.
            if source != &use_input.fact {
                required = required
                    .without_fact_incrementally(&use_input.fact, assumptions)
                    .expect("evaluated mutex_use is an input")
                    .insert_checked_exclusive_authority(source.clone())
                    .map_err(crate::kernel::functions::resource_context_runtime_error)?;
                checked[position].fact = source.clone();
            }
        }
        for (mutex, source, reacquired) in outputs {
            let (next, step, escrow) = produce(&state, &source, &mutex, assumptions)
                .map_err(|error| error.into_runtime_error(&mutex))?;
            state = next;
            evidence = concat_checked_borrow_evidence(&evidence, &step);
            // For a relock the released input is already included in the
            // ordinary call effects. The new escrow has no prior observations.
            if !reacquired && let Some(escrow) = escrow {
                exposed.push((mutex, escrow));
            }
        }
        Ok((
            Arc::new(Self {
                storage,
                borrows: state.borrow_ledger,
                evidence,
                ledger: state.mutex_ledger,
                held: state.opaque_mutex_acquisitions,
                exposed,
                deposited,
            }),
            required,
        ))
    }

    pub(in crate::kernel) fn install(
        &self,
        state: &mut ExecutionState,
        entry: &ExecutionState,
        definitions: &Arc<[crate::kernel::CompositeResourceDefinition]>,
        assumptions: &PureFactContext,
        budget: &mut ExecutionBudget,
        kept: impl Fn() -> crate::kernel::ResourceContext,
    ) -> Result<Vec<MemoryRange>, RuntimeError> {
        state.mutex_ledger = self.ledger.clone();
        state.opaque_mutex_acquisitions = self.held.clone();
        for instance in &self.deposited {
            state.record_mint(
                instance
                    .introduction()
                    .and_then(|introduced| introduced.mint_id),
                crate::kernel::model_fields::minted_instance_origins(instance),
            );
        }
        // Consumed ownership is already a write in the call frame. Only
        // a concrete escrow newly opened by the callee lies outside it.
        let mut forgotten = Vec::new();
        for (mutex, old) in &self.exposed {
            forgotten.extend(
                MutexLedger::forget_escrow(
                    state,
                    old,
                    definitions,
                    assumptions,
                    budget,
                    ProtocolSite::InCall { entry },
                    &kept,
                )
                .map_err(|error| error.into_runtime_error(mutex))?,
            );
        }
        Ok(forgotten)
    }
}

fn selected_share(source: &ResourceFact) -> Result<Option<MutexUseBinding>, MutexTransitionError> {
    match source.resource() {
        Resource::MutexLive(_) => Ok(None),
        Resource::MutexUse(usage) => usage
            .binding
            .map(Some)
            .ok_or_else(|| MutexTransitionError::MissingUse(usage.mutex.clone())),
        _ => unreachable!("checked mutex permission"),
    }
}

fn produce(
    state: &ExecutionState,
    source: &ResourceFact,
    mutex: &Address,
    assumptions: &PureFactContext,
) -> Result<
    (
        ExecutionState,
        CheckedBorrowCallEvidenceSequence,
        Option<ResourceFact>,
    ),
    MutexTransitionError,
> {
    if let Some(error) = super::acquisition_availability_refusal(state, mutex, assumptions) {
        return Err(error);
    }
    let share = selected_share(source)?;
    if let Some(usage) = share {
        let holder = state
            .borrow_participant
            .ok_or("missing mutex use participant")?;
        state
            .borrow_ledger()
            .ok_or("missing mutex use borrow")?
            .check_mutex_use_available(usage, holder, &state.resources)
            .map_err(|error| {
                MutexTransitionError::OwnedRefusal(format!(
                    "mutex_use has an outstanding mutex_guard or reborrow: {error}"
                ))
            })?;
    }
    if state.preserves_mutex_protocols {
        let usage = share.ok_or_else(|| MutexTransitionError::MissingUse(mutex.clone()))?;
        let protocol = AssumedMutexProtocol::bind(state, usage)?;
        let fact = fresh_assumed_guard(mutex)?;
        let mut next = state.clone();
        let (receipt, evidence) = protocol.hold(&mut next, fact, None)?;
        OpaqueMutexAcquisitions::insert(&mut next, receipt);
        return Ok((next, evidence, None));
    }
    let (context, _, exposed) =
        MutexContext::new(state.clone()).begin_acquisition(mutex, share, None, assumptions)?;
    let (next, evidence) = context.into_runtime_transition();
    Ok((next, evidence, exposed))
}

fn consume(
    state: &ExecutionState,
    source: &ResourceFact,
    mutex: &Address,
    owner: &ResourceFact,
    contract: &FunctionContractInterface,
    names: &mut BTreeMap<crate::kernel::ResourceDescription, Option<InstanceId>>,
    budget: &mut ExecutionBudget,
) -> Result<
    (
        ExecutionState,
        CheckedBorrowCallEvidenceSequence,
        Option<crate::kernel::ResourceInstance>,
    ),
    MutexTransitionError,
> {
    let missing = || MutexTransitionError::MissingGuard(mutex.clone());
    // A folded owner and a separately visible guard cannot both supply
    // the same acquisition.
    let supplied = |guard: &ResourceFact| match owner.resource() {
        Resource::MutexGuard(_) => owner == guard,
        Resource::Instance(_) | Resource::Composite { .. } => {
            state.resources.mutex_guard_at(mutex).is_none()
        }
        _ => false,
    };
    if state.preserves_mutex_protocols {
        let held = state
            .opaque_mutex_acquisitions
            .as_ref()
            .ok_or_else(missing)?;
        let receipt = held.receipts.get(mutex).ok_or_else(missing)?;
        if !supplied(&receipt.fact) {
            return Err(missing());
        }
        if &receipt.protocol.use_fact != source {
            return Err("guard lifetime belongs to a different selected mutex_use".into());
        }
        let protocol = &receipt.protocol;
        let (ledger, evidence) = protocol.discharge(protocol.borrows(state)?, receipt.hold)?;
        let mut next = state.clone();
        next.borrow_ledger = Some(ledger);
        next.opaque_mutex_acquisitions = held.without(receipt)?;
        return Ok((next, evidence, None));
    }
    let Some(MutexEntry::Locked {
        initialization,
        epoch,
        lifetime_hold,
        interface,
        ..
    }) = state
        .mutex_ledger
        .as_ref()
        .and_then(|ledger| ledger.get(mutex))
    else {
        return Err(missing());
    };
    let current = MutexGuard {
        mutex: mutex.clone(),
        initialization: *initialization,
        epoch: *epoch,
    };
    if !supplied(&current.resource_fact()) {
        return Err(missing());
    }
    if selected_share(source)? != lifetime_hold.map(|(_, _, binding)| binding) {
        return Err("guard lifetime belongs to a different selected mutex_use".into());
    }
    // The verified body established a deposit of the declared type. Its
    // fields need not be those of any incoming instance. In particular the
    // helper may have changed the fields or folded the state from pieces.
    let deposit = interface
        .as_ref()
        .map(|interface| {
            let ty = interface.description();
            assumed_protocol::mint_protected_instance(
                ty,
                contract.composite_resource_definition(ty.family()),
                names.remove(ty).flatten(),
                state.program_point().id(),
                budget,
            )
        })
        .transpose()?;
    let restored = deposit
        .as_ref()
        .map(|instance| ResourceFact::own(Resource::Instance(instance.clone())));
    let (next, evidence) = MutexContext::new(state.clone())
        .end_acquisition(current, *lifetime_hold, interface.clone(), restored)?
        .into_runtime_transition();
    Ok((next, evidence, deposit))
}

#[cfg(test)]
pub(in crate::kernel) mod tests {
    use super::*;
    use crate::kernel::{
        AuthorityId, ProgramFunction, ResourceSpec, ResourceTerm, ResourceTransferRole,
    };
    use crate::kernel::{
        ExecutionBudget, FunctionOutcome, ProgramExpression, ProgramType, ProgramValue,
        ResourceAccessMode, ResourceContext, ResourceQuantity, ResourceStateSource, Variable,
        program_function, program_skip,
    };

    fn mutex() -> Address {
        Address::symbolic(Variable(851))
    }

    fn spec(guard: bool, role: ResourceTransferRole) -> ResourceSpec {
        spec_at(guard, role, 0)
    }

    fn spec_at(guard: bool, role: ResourceTransferRole, index: u32) -> ResourceSpec {
        let retained_state = if role == ResourceTransferRole::Produce {
            ResourceStateSource::Post
        } else {
            ResourceStateSource::Entry
        };
        let address =
            ProgramExpression::value(ProgramValue::pointer(mutex().offset_by_bytes(index * 64)));
        ResourceSpec::new(
            if guard {
                ResourceTerm::MutexGuard {
                    mutex: Box::new(address),
                    state_source: retained_state,
                }
            } else {
                ResourceTerm::MutexUse {
                    mutex: Box::new(address),
                    state_source: retained_state,
                    protected: None,
                }
            },
            ResourceAccessMode::Own,
            ResourceQuantity::One,
            role,
            retained_state,
        )
        .unwrap()
        .with_authority_binding(
            AuthorityId::from_variable(Variable(853 + u64::from(index) * 2 + u64::from(guard))),
            if guard {
                format!("guard{index}")
            } else {
                format!("access{index}")
            },
        )
        .unwrap()
    }

    fn function(name: &str, role: ResourceTransferRole) -> ProgramFunction {
        let access = spec(false, ResourceTransferRole::Borrow);
        let guard = spec(true, role);
        let (requires, ensures) = match role {
            ResourceTransferRole::Produce => (vec![access.clone()], vec![access, guard]),
            ResourceTransferRole::Consume => (vec![access.clone(), guard], vec![access]),
            _ => unreachable!(),
        };
        program_function(ProgramType::Void, name, vec![], program_skip())
            .with_resource_summary(requires, ensures)
    }

    /// Supply one checked input section and take its ordinary guard output,
    /// as the call engine does around the lifetime change.
    pub(in crate::kernel) fn transfer(
        state: &ExecutionState,
        source: &ResourceFact,
        guard: Option<&ResourceFact>,
        assumptions: &PureFactContext,
    ) -> Result<(ExecutionState, CheckedBorrowCallEvidenceSequence), RuntimeError> {
        use crate::kernel::functions::CheckedResourceFact;
        let role = if guard.is_some() {
            ResourceTransferRole::Consume
        } else {
            ResourceTransferRole::Produce
        };
        let function = function("transfer", role);
        let mut inputs = vec![CheckedResourceFact {
            fact: source.clone(),
            role: ResourceTransferRole::Borrow,
            state_source: ResourceStateSource::Entry,
            section_index: Some(0),
            clause_position: None,
            selected_mutex_source: Some(Arc::new((
                AuthorityId::from_variable(Variable(853)),
                source.clone(),
            ))),
            mutex_storage: Some(Arc::new(super::super::storage_range(
                &mutex(),
                crate::kernel::thread_runtime::MUTEX_STORAGE_BYTES,
            ))),
        }];
        if let Some(guard) = guard {
            inputs.push(CheckedResourceFact {
                fact: guard.clone(),
                role,
                state_source: ResourceStateSource::Entry,
                section_index: Some(1),
                clause_position: None,
                selected_mutex_source: None,
                mutex_storage: None,
            });
        }
        let required = ResourceContext::new()
            .unchecked_with_facts(inputs.iter().map(|input| input.fact.clone()));
        let mut budget = ExecutionBudget::new();
        let (call, _) = GuardCall::prepare(
            state,
            function.contract_interface(),
            &mut inputs,
            required,
            assumptions,
            &mut budget,
        )?;
        let mut next = state.clone();
        call.install(
            &mut next,
            state,
            &Default::default(),
            assumptions,
            &mut budget,
            ResourceContext::new,
        )?;
        next.borrow_ledger = call.borrows.clone();
        next.resources = if let Some(guard) = guard {
            next.resources
                .without_fact_delaying_normalization(guard, assumptions)
                .unwrap()
        } else {
            let issued = super::super::guard_resource(&next, &mutex(), false).unwrap();
            next.resources
                .insert_checked_exclusive_authority(issued)
                .unwrap()
        };
        Ok((next, call.evidence.clone()))
    }

    fn input(function: &ProgramFunction, release: bool) -> ExecutionState {
        let mut state = ExecutionState::new();
        state.resources = ResourceContext::new().unchecked_with_fact(ResourceFact::own(
            Resource::MutexUse(crate::kernel::MutexUseIdentity {
                protected: None,
                binding: None,
                initialization: None,
                mutex: mutex(),
            }),
        ));
        if release {
            state.resources =
                state
                    .resources
                    .unchecked_with_fact(ResourceFact::own(Resource::MutexGuard(
                        crate::kernel::MutexIdentity {
                            epoch: None,
                            mutex: mutex(),
                        },
                    )));
        }
        crate::kernel::api::execution_state_with_borrowed_contract_inputs(
            state,
            function,
            &[],
            &PureFactContext::new(),
        )
        .unwrap()
    }

    fn certifies(
        entry: &ExecutionState,
        function: &ProgramFunction,
        returned: &ExecutionState,
    ) -> bool {
        crate::kernel::functions::function_return_resources_definitionally_established(
            entry,
            function,
            &[],
            &FunctionOutcome::Return {
                value: ProgramValue::Void.into(),
                state: Box::new(returned.clone()),
            },
            &PureFactContext::new(),
            None,
        )
        .is_ok()
    }

    #[test]
    fn helper_export_requires_exact_rooted_input_and_live_owned_receipt() {
        let assumptions = PureFactContext::new();
        let function = function("helper_export_root_a", ResourceTransferRole::Produce);
        let entry = input(&function, false);
        assert!(!certifies(&entry, &function, &entry));
        let (held, _) = super::super::assumed_protocol::opaque_runtime_transition_with_payload(
            &entry,
            &mutex(),
            true,
            &assumptions,
            None,
            &Default::default(),
            None,
            &mut ExecutionBudget::new(),
        )
        .unwrap();
        assert!(permits_return(&held));
        assert!(crate::kernel::eval::return_authority_refusal(&held).is_none());
        assert!(certifies(&entry, &function, &held));
        let other_function = self::function("helper_export_root_b", ResourceTransferRole::Produce);
        let other = input(&other_function, false);
        let mut grafted = held.clone();
        grafted.mutex_input_reservations = other.mutex_input_reservations.clone();
        assert!(!permits_return(&grafted));
        assert!(crate::kernel::eval::return_authority_refusal(&grafted).is_some());
        assert!(!certifies(&entry, &function, &grafted));
        let guard = super::super::guard_resource(&held, &mutex(), false).unwrap();
        let mut hidden = held.clone();
        hidden.resources = hidden
            .resources
            .without_fact_delaying_normalization(&guard, &assumptions)
            .unwrap();
        assert!(!permits_return(&hidden));
        assert!(!certifies(&entry, &function, &hidden));
        let receipt = held
            .opaque_mutex_acquisitions
            .as_ref()
            .unwrap()
            .receipts
            .get(&mutex())
            .unwrap();
        let mut hidden_hold = held.clone();
        hidden_hold.borrow_ledger = Some(
            held.borrow_ledger
                .as_ref()
                .unwrap()
                .hold_mutex_use_with_transition(
                    receipt.protocol.usage,
                    &receipt.protocol.lifetime,
                    receipt.protocol.holder,
                )
                .unwrap()
                .0,
        );
        assert!(!permits_return(&hidden_hold));
        assert!(!certifies(&entry, &function, &hidden_hold));
    }

    #[test]
    fn consumed_helper_guard_must_discharge_its_receipt_not_only_its_atom() {
        let assumptions = PureFactContext::new();
        let function = function("helper_consume_input", ResourceTransferRole::Consume);
        let entry = input(&function, true);
        // The receipt now protects this acquisition, including its last byte.
        let tail = mutex().offset_by_bytes(crate::kernel::thread_runtime::MUTEX_STORAGE_BYTES - 1);
        assert!(abstract_guard_acquisition_refusal(&entry, &tail, &assumptions).is_none());
        assert!(acquisition_availability_refusal(&entry, &tail, &assumptions).is_some());
        assert!(crate::kernel::eval::return_authority_refusal(&entry).is_some());
        assert!(!certifies(&entry, &function, &entry));
        let guard = super::super::guard_resource(&entry, &mutex(), false).unwrap();
        let mut hidden = entry.clone();
        hidden.resources = hidden
            .resources
            .without_fact_delaying_normalization(&guard, &assumptions)
            .unwrap();
        assert!(crate::kernel::eval::return_authority_refusal(&hidden).is_some());
        assert!(!certifies(&entry, &function, &hidden));
        let (released, _) = super::super::assumed_protocol::opaque_runtime_transition_with_payload(
            &entry,
            &mutex(),
            false,
            &assumptions,
            None,
            &Default::default(),
            None,
            &mut ExecutionBudget::new(),
        )
        .unwrap();
        assert!(crate::kernel::eval::return_authority_refusal(&released).is_none());
        assert!(certifies(&entry, &function, &released));
        // Releasing the guard leaves the input's lifetime dependency intact.
        assert!(acquisition_availability_refusal(&released, &tail, &assumptions).is_none());
        assert!(matches!(
            storage_retirement_refusal(&released, &storage_range(&tail, 1), &assumptions),
            Some(RuntimeError::MutexStorageInUse { .. })
        ));
    }

    #[test]
    fn preserving_guard_contract_rejects_a_replacement_acquisition() {
        let assumptions = PureFactContext::new();
        let input = MutexContext::new(ExecutionState::new())
            .initialize_empty(mutex(), 40)
            .unwrap()
            .acquire_current(&mutex(), &assumptions)
            .unwrap();
        let replaced = input
            .release_current(&mutex(), &assumptions)
            .unwrap()
            .acquire_current(&mutex(), &assumptions)
            .unwrap();
        let guard = spec(true, ResourceTransferRole::Borrow);
        let function = program_function(
            ProgramType::Void,
            "preserve_exact_guard",
            vec![],
            program_skip(),
        )
        .with_resource_summary(vec![guard.clone()], vec![guard]);
        assert!(certifies(input.state(), &function, input.state()));
        assert!(!certifies(input.state(), &function, replaced.state()));
    }

    #[test]
    fn a_relock_projects_each_direction_once_from_the_same_permission() {
        use crate::kernel::{DependentTransfer, ResourceBinder, TransferSource};
        use ResourceTransferRole::{Borrow, Consume, Produce};
        let access = spec(false, Borrow);
        let source = access.binding_identity().unwrap();
        let function = program_function(ProgramType::Void, "relock", vec![], program_skip())
            .with_resource_summary(
                vec![spec(true, Consume), access.clone()],
                vec![access, spec(true, Produce)],
            );
        let projection = |variable, role| DependentTransfer {
            identity: ResourceBinder::Instance(InstanceId::from_variable(Variable(variable))),
            name: format!("state{variable}"),
            source: TransferSource::Payload(source),
            role,
            optional: false,
        };
        let accepts = |transfers: &[DependentTransfer]| {
            function
                .clone()
                .with_dependent_transfers(transfers, None)
                .is_ok()
        };
        assert!(accepts(&[
            projection(861, Produce),
            projection(862, Consume)
        ]));
        assert!(!accepts(&[projection(861, Consume)]));
        assert!(!accepts(&[projection(861, Produce)]));
        assert!(!accepts(&[
            projection(861, Consume),
            projection(862, Consume)
        ]));
    }

    #[test]
    fn packaged_guards_require_fixed_ownership_and_one_matching_use_per_guard() {
        use crate::kernel::{CompositeResourceDefinition, SpecProposition};
        use ResourceTransferRole::{Borrow, Consume, Produce};

        let guard = spec(true, Consume).without_authority_binding();
        let access = spec(false, Borrow);
        let package =
            ResourceSpec::composite(ResourceAccessMode::Own, "holding".into(), vec![], vec![])
                .with_role(Produce)
                .with_state_source(ResourceStateSource::Post);
        let accepts = |uses: Vec<ResourceSpec>,
                       body: Vec<ResourceSpec>,
                       outputs: Vec<ResourceSpec>| {
            let mut ensures = uses.clone();
            ensures.extend(outputs);
            let function = program_function(ProgramType::Void, "package", vec![], program_skip())
                .with_composite_resource_definitions(vec![CompositeResourceDefinition::new(
                    "holding",
                    vec![],
                    None,
                    false,
                    body,
                    vec![],
                )])
                .with_resource_summary(uses, ensures);
            crate::kernel::guard_contract_refusal(function.contract_interface()).is_none()
        };
        let uses = vec![access.clone()];
        let body = vec![guard.clone()];
        let output = vec![package.clone()];
        assert!(accepts(uses.clone(), body.clone(), output.clone()));
        // A different mutex, or two possible lifetime shares.
        assert!(!accepts(
            vec![spec_at(false, Borrow, 1)],
            body.clone(),
            output.clone()
        ));
        assert!(!accepts(
            vec![access.clone(), access.clone()],
            body.clone(),
            output.clone()
        ));
        // The outer clause and the path to the guard must both be unconditional.
        let conditional = SpecProposition::Truth(false);
        assert!(!accepts(
            uses.clone(),
            body.clone(),
            vec![package.clone().with_guard(conditional.clone())]
        ));
        assert!(!accepts(
            uses.clone(),
            vec![guard.clone().with_guard(conditional)],
            output.clone()
        ));
        // A second guard in the package or elsewhere in the section
        // would spend the same acquisition twice.
        assert!(!accepts(
            uses.clone(),
            vec![guard.clone(), guard.clone()],
            output.clone()
        ));
        assert!(!accepts(
            uses.clone(),
            body,
            vec![package, spec(true, Produce)]
        ));
        // A transferable guard cannot smuggle out a use permission.
        assert!(!accepts(
            uses,
            vec![guard, access.without_authority_binding()],
            output
        ));
    }

    #[test]
    fn guard_transfers_cannot_be_moved_to_the_opposite_section() {
        let access = spec(false, ResourceTransferRole::Borrow);
        let guard = spec(true, ResourceTransferRole::Consume);
        let wrong = program_function(
            ProgramType::Void,
            "wrong_guard_section",
            vec![],
            program_skip(),
        )
        .with_resource_summary(vec![access.clone()], vec![access, guard]);
        assert!(crate::kernel::guard_contract_refusal(wrong.contract_interface()).is_some());
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/kernel/mutexes/guard_transfers/tests.rs");
    }
}
