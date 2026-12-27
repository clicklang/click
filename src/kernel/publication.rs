//! One-shot release/acquire publication through a C11 `atomic_int`.
//!
//! The front end binds its atomic operations to [`PublicationOperation`];
//! in C these are `atomic_init`, `atomic_store_explicit` and
//! `atomic_load_explicit`, and the names below are those spellings.
//!
//! `atomic_init(&flag, 0)` consumes explicit ownership of the flag's storage
//! for good and mints exactly one `publisher(&flag, P)` and one
//! `subscriber(&flag, P)`, for the payload type `P` its call map names. The
//! publisher's single `memory_order_release` store of a nonzero value
//! surrenders one folded `P`; the subscriber's `memory_order_acquire` load
//! either returns zero and keeps the right, or returns nonzero and exchanges
//! the right for that `P`. Nothing else writes the flag, so a nonzero load
//! observes the one release store. Any other order is refused at the call.
//! The front end's binding names its trusted runtime statement.

use super::prelude::*;
use crate::kernel::thread_runtime::{PublicationOperation, publication_payload};

/// `memory_order_acquire` and `memory_order_release` as `<stdatomic.h>`
/// numbers them.
const MEMORY_ORDER_ACQUIRE: i64 = 2;
const MEMORY_ORDER_RELEASE: i64 = 3;
/// The flag is an `int`.
const FLAG_BYTES: u32 = 4;

fn path(outcome: StatementOutcome) -> StatementExecutionPath {
    StatementExecutionPath::new(outcome, Vec::new().into(), Vec::new())
}

fn refusal(message: impl Into<String>) -> StatementOutcome {
    StatementOutcome::RuntimeError(RuntimeError::FunctionContract(message.into()))
}

fn order_name(order: i64) -> &'static str {
    match order {
        0 => "memory_order_relaxed",
        1 => "memory_order_consume",
        2 => "memory_order_acquire",
        3 => "memory_order_release",
        4 => "memory_order_acq_rel",
        5 => "memory_order_seq_cst",
        _ => "an unknown memory order",
    }
}

/// The checked order argument, or the refusal that names it.
fn required_order(
    value: &ProgramValue,
    required: i64,
    operation: &str,
    assumptions: &PureFactContext,
) -> Result<(), StatementOutcome> {
    let ProgramValue::Int32(term) = value else {
        return Err(refusal(format!(
            "{operation} requires a constant memory order"
        )));
    };
    let Some(order) = super::assumptions::exact_signed_constant_view(
        crate::kernel::MachineOperandView::Shared(term.operand_root()),
        assumptions,
    ) else {
        return Err(refusal(format!(
            "{operation} requires a constant memory order"
        )));
    };
    if order != required {
        return Err(refusal(format!(
            "{operation} with {} is not supported; one-shot publication uses {}",
            order_name(order),
            order_name(required)
        )));
    }
    Ok(())
}

pub(super) fn execute_publication_paths(
    state: &ExecutionState,
    target: Option<&BindingName>,
    operation: PublicationOperation,
    function_name: &str,
    arguments: &[ProgramExpression],
    assumptions: &PureFactContext,
    environment: &ExecutionEnvironment,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    let arity = operation.arity();
    let transport = environment
        .selected_call_binders
        .as_ref()
        .filter(|transport| transport.names_call_to(function_name));
    let payload = transport.and_then(|transport| {
        transport
            .type_arguments
            .get(&publication_payload().variable())
    });
    if state.pending_thread_create.is_some()
        || environment.selected_call_contract.is_some()
        || arguments.len() != arity
    {
        return Ok(vec![path(refusal(format!(
            "{function_name} requires a direct {arity}-argument call with no unresolved earlier create"
        )))]);
    }
    if operation == PublicationOperation::Init && payload.is_none() {
        return Ok(vec![path(refusal(format!(
            "{function_name} names the resource it publishes: step({function_name}, {{ payload: P(..) }})",
        )))]);
    }
    if operation != PublicationOperation::Init
        && transport.is_some_and(|transport| !transport.bindings.is_empty())
    {
        return Ok(vec![path(refusal(format!(
            "{function_name} selects its publication right by the flag; it takes no call map"
        )))]);
    }
    let mut paths = Vec::new();
    for argument_path in super::functions::evaluate_program_arguments_paths(
        state,
        arguments,
        assumptions,
        budget,
        Some(environment),
    )? {
        if let Some(outcome) = argument_path.outcome {
            paths.push(StatementExecutionPath {
                outcome: match outcome {
                    FunctionOutcome::UndefinedBehavior(error) => {
                        StatementOutcome::UndefinedBehavior(error)
                    }
                    FunctionOutcome::RuntimeError(error) => StatementOutcome::RuntimeError(error),
                    _ => refusal(format!("{function_name} argument did not evaluate")),
                },
                facts: argument_path.facts,
                obligations: argument_path.obligations,
                ..path(refusal(""))
            });
            continue;
        }
        let current = super::reasoning::path_facts::assumptions_with_path_context(
            assumptions,
            &argument_path.facts,
            &argument_path.obligations,
        );
        let ProgramValue::Pointer(flag) = &argument_path.values[0] else {
            paths.push(path(refusal(format!(
                "{function_name} requires an atomic flag pointer"
            ))));
            continue;
        };
        if flag.is_null() {
            paths.push(path(refusal(format!(
                "{function_name} requires a nonnull atomic flag pointer"
            ))));
            continue;
        }
        let flag = flag.address().clone();
        let outcome = match operation {
            PublicationOperation::Init => initialize(
                function_name,
                state,
                &flag,
                &argument_path.values[1],
                payload.expect("checked payload"),
                &current,
                environment,
            )
            .map(|state| (state, None)),
            PublicationOperation::Store => release_store(
                function_name,
                state,
                &flag,
                &argument_path.values[1],
                &argument_path.values[2],
                &current,
                environment,
                budget,
            )?
            .map(|state| (state, None)),
            PublicationOperation::Load => acquire_load(
                function_name,
                state,
                &flag,
                &argument_path.values[1],
                &current,
                environment,
                budget,
            )?
            .map(|(state, value)| (state, Some(value))),
        };
        {
            let facts = argument_path.facts.clone();
            let mut obligations = argument_path.obligations.clone();
            let mut call_result = None;
            let outcome = match outcome {
                Err(outcome) => outcome,
                Ok((mut next, loaded)) => {
                    call_result = loaded.clone();
                    let assigned = match (target, loaded) {
                        (Some(target), Some(value)) => super::loops::assign_call_result(
                            &mut next,
                            target,
                            value,
                            &mut obligations,
                            &current,
                        ),
                        (Some(_), None) => Err(RuntimeError::TypeMismatch),
                        (None, _) => Ok(()),
                    };
                    match assigned {
                        Ok(()) => StatementOutcome::Normal(Box::new(next)),
                        Err(error) => StatementOutcome::RuntimeError(error),
                    }
                }
            };
            paths.push(
                StatementExecutionPath::new(outcome, facts, obligations)
                    .with_call_result(call_result),
            );
        }
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

/// Whether the body of `family`, or of a resource in it, has a `views`. A
/// view is a borrow someone else must take back, and a published resource is
/// never given back, so its lender could write what the reader still views.
/// Costs the definitions the payload is made of. `definitions` hold every
/// resource with a body, sorted by name; an abstract resource has none.
fn packages_a_view(
    family: &str,
    definitions: &[crate::kernel::CompositeResourceDefinition],
) -> bool {
    let mut seen = std::collections::BTreeSet::from([family]);
    let mut pending = vec![family];
    while let Some(name) = pending.pop() {
        let Ok(index) = definitions.binary_search_by(|definition| definition.name().cmp(name))
        else {
            continue;
        };
        let definition = &definitions[index];
        let arms = || definition.matched.iter().flat_map(|body| &body.arms);
        for spec in definition
            .contains
            .iter()
            .chain(arms().flat_map(|arm| &arm.contains))
        {
            crate::instrumentation::record_deterministic_work(1);
            if spec.is_view() {
                return true;
            }
            if let Some(child) = spec.contained_definition_name()
                && seen.insert(child)
            {
                pending.push(child);
            }
        }
        for child in definition
            .children
            .iter()
            .chain(arms().flat_map(|arm| &arm.children))
        {
            crate::instrumentation::record_deterministic_work(1);
            if seen.insert(&child.resource) {
                pending.push(&child.resource);
            }
        }
    }
    false
}

/// Consumes the flag's explicit storage ownership and mints both rights.
fn initialize(
    name: &str,
    state: &ExecutionState,
    flag: &Address,
    value: &ProgramValue,
    payload: &crate::kernel::ResourceDescription,
    assumptions: &PureFactContext,
    environment: &ExecutionEnvironment,
) -> Result<ExecutionState, StatementOutcome> {
    if !matches!(value, ProgramValue::Int32(term) if super::assumptions::exact_signed_constant_view(crate::kernel::MachineOperandView::Shared(term.operand_root()), assumptions) == Some(0))
    {
        return Err(refusal(format!(
            "{name} of a publication flag stores 0: a nonzero flag means published",
        )));
    }
    if !payload.schema().fields().is_empty() {
        return Err(refusal(
            "the published resource must have no fields in the one-shot publication subset",
        ));
    }
    if packages_a_view(payload.family(), &environment.modeled_mutex_definition_list) {
        return Err(refusal(format!(
            "the published resource `{}` must own everything it describes: its body has a `views`, and publishing would keep that borrow after it ends",
            payload.family()
        )));
    }
    if assumptions.decide_boolean_operand(
        StoredConditionTerm::pointer_aligned(flag.clone(), u64::from(FLAG_BYTES)).producer_view(),
    ) != Some(true)
    {
        return Err(StatementOutcome::RuntimeError(
            RuntimeError::MissingMutexStorageAlignment {
                mutex: flag.clone(),
                alignment: FLAG_BYTES,
            },
        ));
    }
    let resources = state
        .resources
        .clone()
        .without_owned_storage_access(flag, FLAG_BYTES, assumptions)
        .ok_or_else(|| {
            StatementOutcome::RuntimeError(RuntimeError::MissingResource {
                resource: Box::new(ResourceFact::own_memory(MemoryRange::object(
                    flag.clone(),
                    crate::kernel::LayoutSize::Bytes(FLAG_BYTES),
                ))),
            })
        })?;
    let rights = [PublicationSide::Publisher, PublicationSide::Subscriber].map(|side| {
        ResourceFact::own(Resource::Publication(PublicationRight::new(
            side,
            flag.clone(),
            payload.clone(),
        )))
    });
    let resources = resources
        .try_compose_with_facts_delaying_normalization(rights, assumptions)
        .map_err(|_| refusal("publication rights conflict with current resources"))?;
    let mut next = state.clone();
    next.resources = resources;
    Ok(next)
}

/// `resources` with the storage of each flag in `block` whose two rights are
/// both held here, in place of those rights. Nobody else can then publish
/// through the flag or receive from it. `None` when there is no such flag.
pub(in crate::kernel) fn with_unshared_flag_storage(
    resources: &ResourceContext,
    block: &crate::kernel::AddressBase,
) -> Option<ResourceContext> {
    let assumptions = PureFactContext::new();
    let mut returned = None;
    for flag in resources.publication_flags_in_block(block) {
        let held = returned.as_ref().unwrap_or(resources);
        let (Some(publisher), Some(subscriber)) = (
            held.publication_right_at(PublicationSide::Publisher, &flag),
            held.publication_right_at(PublicationSide::Subscriber, &flag),
        ) else {
            continue;
        };
        let spent = held
            .clone()
            .without_fact_delaying_normalization(publisher, &assumptions)?
            .without_fact_delaying_normalization(subscriber, &assumptions)?;
        returned = Some(
            spent.unchecked_with_fact(ResourceFact::own_memory(MemoryRange::object(
                flag,
                crate::kernel::LayoutSize::Bytes(FLAG_BYTES),
            ))),
        );
    }
    returned
}

/// The owned folded payload a right publishes.
fn payload_fact(right: &PublicationRight) -> ResourceFact {
    ResourceFact::own(Resource::Composite {
        name: right.payload().family().to_string(),
        arguments: right.payload().arguments().clone(),
    })
}

/// Surrenders the publisher right and one folded payload, and forgets the
/// payload's memory as an unlock forgets protected memory.
fn release_store(
    name: &str,
    state: &ExecutionState,
    flag: &Address,
    desired: &ProgramValue,
    order: &ProgramValue,
    assumptions: &PureFactContext,
    environment: &ExecutionEnvironment,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Result<ExecutionState, StatementOutcome>> {
    if let Err(outcome) = required_order(order, MEMORY_ORDER_RELEASE, name, assumptions) {
        return Ok(Err(outcome));
    }
    let ProgramValue::Int32(desired) = desired else {
        return Ok(Err(refusal(format!("{name} stores an int"))));
    };
    let zero = StoredConditionTerm::written_int32_zero_test(desired.operand_root());
    if assumptions.decide_boolean_operand(zero.producer_view()) != Some(false) {
        return Ok(Err(refusal(
            "a publishing store must store a value proven nonzero",
        )));
    }
    let Some(right_fact) = state
        .resources
        .publication_right_at(PublicationSide::Publisher, flag)
        .cloned()
    else {
        return Ok(Err(refusal(
            "a release store to a publication flag requires owns publisher(flag, P)",
        )));
    };
    let Resource::Publication(right) = right_fact.resource() else {
        unreachable!()
    };
    let payload = payload_fact(right);
    let ranges = super::functions::checked_owned_memory_ranges(
        &payload,
        &environment.modeled_mutex_definition_list,
        state,
        assumptions,
    );
    let Some(resources) = state
        .resources
        .clone()
        .without_fact_delaying_normalization(&right_fact, assumptions)
        .and_then(|resources| resources.without_fact_delaying_normalization(&payload, assumptions))
    else {
        return Ok(Err(StatementOutcome::RuntimeError(
            RuntimeError::MissingResource {
                resource: Box::new(payload),
            },
        )));
    };
    if !state.keeps_open_members(state.resources(), &resources, assumptions) {
        return Ok(Err(refusal(super::population_access::OPEN_MEMBER_REFUSAL)));
    }
    let Some(ranges) = ranges else {
        return Ok(Err(refusal(
            "the published resource has no checked memory footprint",
        )));
    };
    let mut next = state.clone();
    next.resources = resources;
    forget_payload(
        next,
        &state.resources,
        &ranges,
        false,
        assumptions,
        environment,
        budget,
    )
    .map(Ok)
}

/// `state` with every observation of a payload's memory `ranges` forgotten.
/// `state` does not own the payload; `before` is what it owned before the
/// operation. The other side of the flag may write that memory, so both the
/// store that gives it up and the load that may receive it (`receiving`)
/// forget it.
fn forget_payload(
    state: ExecutionState,
    before: &ResourceContext,
    ranges: &[MemoryRange],
    receiving: bool,
    assumptions: &PureFactContext,
    environment: &ExecutionEnvironment,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<ExecutionState> {
    if ranges.is_empty() {
        return Ok(state);
    }
    let kept = super::functions::ownership_kept_from_payload(
        ranges,
        receiving,
        || state.owners_kept_outside_open_members(&state.resources, assumptions),
        &environment.modeled_mutex_definition_list,
        assumptions,
    );
    let memory = state.memory().clone().with_call_memory_havoc(
        budget.allocate_kernel_variable()?,
        ranges,
        assumptions,
        kept.as_ref(),
    );
    let mut next = state;
    // The payload may hold the guard cells of an iterated fact this
    // context keeps. Its reader may change them and hand them back.
    next.resources = next.resources.clone().invalidate_iterated_facts(
        next.memory(),
        &memory,
        false,
        Some((before, assumptions)),
        None,
    );
    next.set_memory_directly(memory);
    let kept = next.resources().clone();
    super::functions::refresh_locals_after_forgetting(&mut next, ranges, &kept, assumptions);
    Ok(next)
}

/// Returns a fresh value. With the subscriber right, the right is marked as
/// read through that value; the C branch that decides whether it is zero
/// keeps the right or exchanges it for the payload
/// ([`resolve_observed_publications`]). Without the right a load observes
/// some value and receives nothing.
fn acquire_load(
    name: &str,
    state: &ExecutionState,
    flag: &Address,
    order: &ProgramValue,
    assumptions: &PureFactContext,
    environment: &ExecutionEnvironment,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Result<(ExecutionState, ProgramValue), StatementOutcome>> {
    if let Err(outcome) = required_order(order, MEMORY_ORDER_ACQUIRE, name, assumptions) {
        return Ok(Err(outcome));
    }
    let variable = budget.allocate_kernel_variable()?;
    let value = super::functions::symbolic_call_result(ProgramType::Int32, variable);
    let Some(right_fact) = state
        .resources
        .publication_right_at(PublicationSide::Subscriber, flag)
        .cloned()
    else {
        return Ok(Ok((state.clone(), value)));
    };
    let Resource::Publication(right) = right_fact.resource() else {
        unreachable!()
    };
    if right.observed.is_some() {
        return Ok(Err(refusal(
            "an earlier acquire load's value has not been tested by a C branch, so the subscriber right is not yet kept or exchanged",
        )));
    }
    let Some(resources) = state
        .resources
        .clone()
        .without_fact_delaying_normalization(&right_fact, assumptions)
    else {
        return Ok(Err(refusal("the subscriber right could not be consumed")));
    };
    let Some(ranges) = super::functions::checked_owned_memory_ranges(
        &payload_fact(right),
        &environment.modeled_mutex_definition_list,
        state,
        assumptions,
    ) else {
        return Ok(Err(refusal(
            "the published resource has no checked memory footprint",
        )));
    };
    let mut observed = right.clone();
    observed.observed = Some(StoredProgramValue::from(ExecutionValue::Shared(
        KernelTerm::variable(KernelType::Program(ProgramType::Int32), variable),
    )));
    let mut next = state.clone();
    // The load changes only the selected subscriber's observation value.
    // The flag, side, and custody were already established by that right.
    next.resources =
        resources.unchecked_with_fact(ResourceFact::own(Resource::Publication(observed)));
    // The caller may know the payload as it was at function entry, before
    // the publisher's last writes.
    let next = forget_payload(
        next,
        &state.resources,
        &ranges,
        true,
        assumptions,
        environment,
        budget,
    )?;
    Ok(Ok((next, value)))
}

/// The nonzero acquire selects the unique release of this right's payload.
/// Spending its subscriber occurrence authorizes installing the folded
/// payload beside that occurrence's residual frame.
pub(in crate::kernel) struct PublishedPayloadReceipt {
    residual: ResourceContext,
    payload: ResourceFact,
}

impl PublishedPayloadReceipt {
    pub(in crate::kernel) fn into_parts(self) -> (ResourceContext, ResourceFact) {
        (self.residual, self.payload)
    }
}

/// Settles each subscriber right read by an acquire load whose value the
/// branch facts now decide: zero keeps the right, nonzero exchanges it for
/// the published payload. Undecided rights stay observed. Only the flags of
/// observed rights are consulted, through the publication index.
pub(crate) fn resolve_observed_publications(
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> ExecutionState {
    let observed = state.resources.observed_publication_rights();
    if observed.is_empty() {
        return state.clone();
    }
    let mut next = state.clone();
    for fact in observed {
        let Resource::Publication(right) = fact.resource() else {
            continue;
        };
        let Some(ProgramValue::Int32(term)) = right.observed() else {
            continue;
        };
        let zero = StoredConditionTerm::written_int32_zero_test(term.operand_root());
        let Some(unpublished) = assumptions.decide_boolean_operand(zero.producer_view()) else {
            continue;
        };
        let Some(resources) = next
            .resources
            .clone()
            .without_fact_delaying_normalization(&fact, assumptions)
        else {
            continue;
        };
        if unpublished {
            let mut kept = right.clone();
            kept.observed = None;
            next.resources =
                resources.unchecked_with_fact(ResourceFact::own(Resource::Publication(kept)));
        } else {
            next.resources = ResourceContext::receive_published_payload(
                PublishedPayloadReceipt {
                    residual: resources,
                    payload: payload_fact(right),
                },
                assumptions,
            );
        }
    }
    next
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{ResourceDescription, ResourceFieldSchema};

    #[test]
    fn publication_keeps_the_written_zero_comparison_for_literal_statuses() {
        use crate::kernel::{
            CompareRelation, KernelTermExport, MachineIntegerType, MachineOperandView::Shared,
            VerificationSession, test_terms::int32_literal,
        };
        let _session = VerificationSession::enter();
        let zero = int32_literal(0);
        let exports = KernelTermExport::machine_export_count();
        for bits in [0, 1, u32::MAX] {
            let value = int32_literal(bits);
            let status = StoredConditionTerm::written_int32_zero_test(&value);
            let Some((
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [Shared(left), Shared(right)],
            )) = status.producer_view().comparison()
            else {
                panic!("expected the publication comparison")
            };
            assert_eq!([left, right], [&value, &zero]);
            assert_eq!(
                PureFactContext::new().decide_boolean_operand(status.producer_view()),
                Some(bits == 0)
            );
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    fn flag(index: usize) -> Address {
        Address::new(
            format!("publication-flag-{index}").into(),
            AddressOffset::constant(0),
        )
    }

    fn payload(index: usize) -> ResourceDescription {
        ResourceDescription::new(
            "ready_payload".to_string(),
            vec![ProgramValue::pointer(flag(index)).into()].into(),
            ResourceFieldSchema::new(vec![]).expect("empty schema"),
        )
    }

    /// Declares `ready_payload(channel) { owns *channel; }`.
    fn environment() -> ExecutionEnvironment {
        let channel = ProgramExpression::Variable("channel".into());
        let cell = MemorySegment::new(
            channel,
            ProgramExpression::value(int32(0)),
            ProgramExpression::value(int32(1)),
        );
        ExecutionEnvironment::new().with_modeled_mutex_definitions(
            [(
                "ready_payload".to_string(),
                CompositeResourceDefinition::new(
                    "ready_payload",
                    vec![ProgramParameter::new("channel", ProgramType::Int32.ptr())],
                    None,
                    false,
                    vec![ResourceSpec::owned_memory(cell)],
                    vec![],
                ),
            )]
            .into(),
        )
    }

    fn right(side: PublicationSide, index: usize) -> ResourceFact {
        ResourceFact::own(Resource::Publication(PublicationRight::new(
            side,
            flag(index),
            payload(index),
        )))
    }

    /// Subscriber rights for flags `0..subscribers`, beside `unrelated`
    /// other flags' publisher rights and as many owned cells.
    fn state(subscribers: usize, unrelated: usize) -> ExecutionState {
        let mut memory = SymbolicMemory::new();
        let mut resources = ResourceContext::new();
        for index in 0..subscribers {
            resources = resources.unchecked_with_fact(right(PublicationSide::Subscriber, index));
        }
        for index in subscribers..subscribers + unrelated {
            let cell = Address::new(
                format!("unrelated-cell-{index}").into(),
                AddressOffset::constant(0),
            );
            memory = memory
                .with_block(cell.base.clone(), 4)
                .store(cell.clone(), int32(0));
            resources = resources
                .unchecked_with_fact(right(PublicationSide::Publisher, index))
                .unchecked_with_fact(ResourceFact::own_memory(
                    crate::kernel::test_terms::int32_literal_range(cell, 0, 1),
                ));
        }
        ExecutionState::new()
            .with_memory(memory)
            .with_resource_context(resources)
    }

    #[test]
    fn acquire_observation_retains_the_minted_result_root() {
        let _session = crate::kernel::VerificationSession::enter();
        let (next, value) = acquire_load(
            "atomic_load_explicit",
            &state(1, 0),
            &flag(0),
            &int32(2),
            &PureFactContext::new(),
            &environment(),
            &mut ExecutionBudget::new(),
        )
        .unwrap()
        .unwrap();
        let right = next
            .resources
            .publication_right_at(PublicationSide::Subscriber, &flag(0))
            .unwrap();
        let Resource::Publication(right) = right.resource() else {
            panic!("publication");
        };
        let stored = right.observed.as_ref().unwrap();
        assert!(
            stored.root().is_some(),
            "the minted observation stays common"
        );
        assert_eq!(stored.old_form(), &value);
    }

    /// Acquire-loads every subscriber flag, then settles them all as
    /// published, returning the deterministic work of each phase.
    fn acquire_and_settle(subscribers: usize, unrelated: usize) -> (usize, usize) {
        let state = state(subscribers, unrelated);
        let empty = PureFactContext::new();
        let environment = environment();
        let mut budget = ExecutionBudget::new();
        let mut values = Vec::new();
        // The first load files each cell written so far under its owner,
        // once. Later loads and calls follow that index's changes, so the
        // work measured below starts from a memory already filed.
        let (filed, filing) = crate::instrumentation::measure_deterministic_work(|| {
            acquire_load(
                "atomic_load_explicit",
                &state,
                &flag(0),
                &int32(2),
                &empty,
                &environment,
                &mut budget,
            )
            .unwrap()
            .unwrap()
            .0
        });
        assert!(filing <= 64 + 16 * (subscribers + unrelated));
        let state = state.with_memory(filed.memory().clone());
        let (observed, load_work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut current = state.clone();
            for index in 0..subscribers {
                let (next, value) = acquire_load(
                    "atomic_load_explicit",
                    &current,
                    &flag(index),
                    &int32(2),
                    &empty,
                    &environment,
                    &mut budget,
                )
                .unwrap()
                .unwrap();
                values.push(value);
                current = next;
            }
            current
        });
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        let published = values
            .into_iter()
            .fold(PureFactContext::new(), |facts, value| {
                let ProgramValue::Int32(term) = value else {
                    unreachable!()
                };
                facts.assume_proposition(Proposition::condition_is(
                    StoredConditionTerm::written_int32_zero_test(term.operand_root()),
                    false,
                ))
            });
        assert_eq!(
            observed.resources.observed_publication_rights().len(),
            subscribers
        );
        let (settled, settle_work) = crate::instrumentation::measure_deterministic_work(|| {
            resolve_observed_publications(&observed, &published)
        });
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
        assert!(!settled.resources.has_observed_publication_rights());
        for index in 0..subscribers {
            assert!(
                settled
                    .resources
                    .publication_right_at(PublicationSide::Subscriber, &flag(index))
                    .is_none()
            );
            assert!(settled.resources.satisfies_fact(
                &payload_fact(&PublicationRight::new(
                    PublicationSide::Subscriber,
                    flag(index),
                    payload(index)
                )),
                &empty,
            ));
        }
        assert!(load_work > 0 && settle_work > 0);
        (load_work, settle_work)
    }

    #[test]
    fn one_acquire_and_settle_ignore_unrelated_flags_and_resources() {
        let samples = [8usize, 16, 32, 64]
            .into_iter()
            .map(|unrelated| (unrelated, acquire_and_settle(1, unrelated)))
            .collect::<Vec<_>>();
        let (_, (first_load, first_settle)) = samples[0];
        let (_, (last_load, last_settle)) = samples[samples.len() - 1];
        // Eight times the unrelated context may cost an indexed lookup's
        // logarithmic factor, never a pass over the context.
        assert!(
            last_load <= first_load * 2 && last_settle <= first_settle * 2,
            "publication work grew with unrelated resources: {samples:?}"
        );
    }

    #[test]
    fn a_flag_gives_its_storage_back_only_for_both_rights() {
        let owner = ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
            flag(0),
            0,
            4,
            1,
        ));
        let empty = PureFactContext::new();
        let samples = [8usize, 16, 32, 64].map(|unrelated| {
            let subscriber_only = ResourceContext::new().unchecked_with_facts(
                (0..unrelated).map(|index| right(PublicationSide::Subscriber, index)),
            );
            assert!(with_unshared_flag_storage(&subscriber_only, &flag(0).base).is_none());
            let both = subscriber_only.unchecked_with_fact(right(PublicationSide::Publisher, 0));
            let (returned, work) = crate::instrumentation::measure_deterministic_work(|| {
                with_unshared_flag_storage(&both, &flag(0).base).expect("both rights are held")
            });
            assert!(returned.satisfies_fact(&owner, &empty));
            assert!(
                returned
                    .publication_right_at(PublicationSide::Subscriber, &flag(0))
                    .is_none()
            );
            assert_eq!(returned.facts().len(), unrelated);
            work
        });
        assert!(
            samples[3] <= samples[0] * 2,
            "returning one flag's storage grew with unrelated flags: {samples:?}"
        );
    }

    #[test]
    fn settling_reads_scales_with_the_reads_settled() {
        let samples = [8usize, 16, 32, 64]
            .into_iter()
            .map(|subscribers| (subscribers, acquire_and_settle(subscribers, 8)))
            .collect::<Vec<_>>();
        for pair in samples.windows(2) {
            let ((_, (load, settle)), (_, (next_load, next_settle))) = (pair[0], pair[1]);
            assert!(
                next_load <= load * 3 && next_settle <= settle * 3,
                "publication work grew faster than the reads: {samples:?}"
            );
        }
    }
}
