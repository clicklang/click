//! Admission of calls whose contracts touch populations, mutexes and authority resources: which assumed contracts may update an authority population, and the member, quantity and control effects a verified or preserving contract may have.

use super::*;
use crate::kernel::population_authority::storage_creation::CreationRefusal;
use crate::kernel::primitives::PopulationReach;
use crate::kernel::{CompareRelation, MachineIntegerType};

/// Whether any resource the contract moves can touch a population: a
/// population authority, a mutex protocol resource, an abstract token not
/// known to be ordinary, or a family that reaches an authorized family. A contract over ordinary
/// families and memory alone has no population effect.
pub(in crate::kernel) fn contract_reaches_population(
    interface: &FunctionContractInterface,
) -> bool {
    interface
        .resource_requires()
        .iter()
        .chain(interface.resource_ensures())
        .chain(interface.resource_constructors())
        .any(|spec| spec_reaches_population(interface, spec))
}

pub(super) fn spec_reaches_population(
    interface: &FunctionContractInterface,
    spec: &ResourceSpec,
) -> bool {
    population_reach(interface, spec) != PopulationReach::None
}

fn population_reach(interface: &FunctionContractInterface, spec: &ResourceSpec) -> PopulationReach {
    if matches!(
        spec.family(),
        ResourceFamily::MutexGuard | ResourceFamily::MutexLive | ResourceFamily::MutexUse
    ) || matches!(spec.term(), ResourceTerm::PopulationAuthority { .. })
    {
        return PopulationReach::Managed;
    }
    if let ResourceTerm::Token { name, .. } = spec.term()
        && (name == ResourceFact::ALLOCATION_RESOURCE_NAME
            || interface.is_ordinary_abstract_family(name))
    {
        return PopulationReach::None;
    }
    match spec.contained_definition_name() {
        Some(name) => interface
            .composite_resource_definition(name)
            .map_or(PopulationReach::Managed, |definition| {
                definition.population_reach
            }),
        None => PopulationReach::None,
    }
}

/// Unadmitted calls cannot update an authority population. Verified effects
/// and explicitly preserving assumed interfaces are checked at their own call
/// boundaries; allocation/free use separate statement forms.
pub(super) fn authority_call_refusal() -> RuntimeError {
    RuntimeError::FunctionContract(AUTHORITY_ASSUMED_CALL_REFUSAL.to_string())
}

/// Why an unverified call whose contract changes a population or mutex
/// resource is refused, and the two ways to admit it.
pub(in crate::kernel) const AUTHORITY_ASSUMED_CALL_REFUSAL: &str = "the called function is not verified and its assumed contract changes a population or mutex resource; verify the function, or give it a contract that returns those resources unchanged";

/// Only authorities in a control's fixed body can protect member clauses.
/// The flattened payloads of different variants are never held together.
pub(super) fn control_member_families(
    definition: &CompositeResourceDefinition,
) -> impl Iterator<Item = &str> {
    let children = if definition.payloads.is_some() {
        &[][..]
    } else {
        definition.contains()
    };
    children.iter().filter_map(|child| {
        crate::instrumentation::record_deterministic_work(1);
        let ResourceTerm::PopulationAuthority { protected, .. } = child.term() else {
            return None;
        };
        let ResourceTerm::Composite { name, .. } = protected.resource.term() else {
            return None;
        };
        Some(name.as_str())
    })
}

/// Authorities available at entry. A control inside a mutex becomes
/// available only upon acquisition, whose effects are accounted separately.
pub(super) fn authority_protected_families(
    interface: &FunctionContractInterface,
) -> BTreeSet<&str> {
    let mut protected_families = BTreeSet::new();
    for input in interface.resource_requires() {
        match input.term() {
            ResourceTerm::PopulationAuthority { protected, .. } => {
                if let ResourceTerm::Composite { name, .. } = protected.resource.term() {
                    protected_families.insert(name.as_str());
                }
            }
            ResourceTerm::Composite { name, .. } => {
                if let Some(definition) = interface.composite_resource_definition(name) {
                    protected_families.extend(control_member_families(definition));
                }
            }
            _ => {}
        }
    }
    // An authority over another anchor of the same family can be a
    // companion. Its presence cannot make an acquired change apply twice.
    protected_families.retain(|family| {
        !interface
            .resource_transfer_rule
            .acquired_members
            .families
            .contains(*family)
    });
    protected_families
}

/// A returned pointer can be the sole argument of a produced member.
/// Bind its checked occurrence to the argument named by an explicit pointer
/// equality, before handing it to the ledger. A numeric address equality
/// carries no provenance. An ambiguous result has no such binding.
///
/// Both standalone checking and call application run this after evaluation.
/// The original expression is unchanged and the exchange still requires the
/// exact authority, member custody and live storage.
pub(super) fn bind_returned_member(
    interface: &FunctionContractInterface,
    mut fact: ResourceFact,
    assumptions: &PureFactContext,
) -> ResourceFact {
    if let ResourceFact::Own(Resource::Composite { name, arguments }, _) = &mut fact
        && let Some(pointer) = arguments.only_pointer()
        && matches!(pointer.address().base, AddressBase::Symbolic(_))
        && interface
            .composite_resource_definition(name)
            .is_some_and(CompositeResourceDefinition::is_authorized)
        && let Some(anchor) = assumptions
            .equality_graph
            .admitted
            .pointer_value_classes
            .unique_direct_alias(pointer)
        && anchor.program_type() == pointer.program_type()
        && !matches!(anchor.address().base, AddressBase::Symbolic(_))
    {
        *arguments = vec![ProgramValue::Pointer(anchor.clone()).into()].into();
    }
    fact
}

/// A change to one exact population, bound to an owned contract occurrence.
/// A worker can retain it until join without retaining a contract or a state.
#[derive(Clone, Debug)]
pub(in crate::kernel) struct MemberExchange {
    pub(in crate::kernel) description: ResourceDescription,
    pub(super) block: AddressBase,
    pub(super) produce: bool,
    pub(super) quantity: StoredMachineTerm,
    pub(super) exclusive: bool,
}

impl MemberExchange {
    fn apply(
        &self,
        events: &CreationEvents,
        assumptions: &PureFactContext,
    ) -> Result<CreationEvents, CreationRefusal> {
        let (next, _) = if self.exclusive {
            events.checked_exclusive_member_exchange_quantity(
                &self.block,
                &self.description,
                self.produce,
                self.quantity.operand_view(),
                assumptions,
            )
        } else {
            events.checked_member_exchange_quantity(
                &self.block,
                &self.description,
                self.produce,
                self.quantity.operand_view(),
                assumptions,
            )
        }?;
        Ok(next)
    }

    /// The control stays folded in the mutex. Lend only its ledger authority
    /// for the duration of the exchange, for a call or a collected worker.
    pub(in crate::kernel) fn apply_acquired(
        &self,
        events: &CreationEvents,
        caller: &CreationEvents,
        assumptions: &PureFactContext,
    ) -> Result<CreationEvents, CreationRefusal> {
        let lent = events.transfer_call_fact(caller, events, &self.description, true)?;
        self.apply(&lent, assumptions)?
            .transfer_call_fact(events, caller, &self.description, true)
    }
}

/// In a standalone proof a typed use can be the first mention of this
/// population. Enter it with an unknown total and the caller's original
/// members. Return the checked residual to the caller, leaving the callee
/// exactly its reservation. The callee's expanded context can omit the
/// heads of members with empty bodies.
fn enter_acquired_population(
    events: &CreationEvents,
    caller: &CreationEvents,
    original: &ResourceContext,
    residual: &ResourceContext,
    member: &Resource,
    description: &ResourceDescription,
    assumptions: &PureFactContext,
) -> Result<CreationEvents, CreationRefusal> {
    let owned = |resources: &ResourceContext| {
        resources
            .exact_resource_facts(member)
            .into_iter()
            .filter_map(|fact| fact.owned_quantity())
            .try_fold(0u32, u32::checked_add)
            .ok_or(CreationRefusal::InvalidQuantity)
    };
    let retained = owned(residual)?;
    let total = owned(original)?;
    let entered = events
        .import_acquired_control_population(description, total, None)?
        .transfer_call_fact(events, caller, description, true)?;
    if retained == 0 {
        Ok(entered)
    } else {
        entered.transfer_call_fact_quantity(
            events,
            caller,
            description,
            false,
            &KernelTerm::int32_literal(retained),
            assumptions,
        )
    }
}

/// Use the reservation of each consumed clause and the checked occurrence of
/// each produced clause. No member expression is evaluated again at a call.
pub(super) fn apply_member_transfers(
    interface: &FunctionContractInterface,
    transfer: &FunctionResourceTransfer,
    retires: bool,
    produced: &BTreeMap<usize, ResourceFact>,
    caller: &ExecutionState,
    post: &mut ExecutionState,
    suspended: bool,
    assumptions: &PureFactContext,
) -> Result<Vec<MemberExchange>, String> {
    let plan = &interface.resource_transfer_rule.acquired_members;
    // The direct-authority rules select a single change or a bounded
    // exchange. Bind those clauses to the very same checked occurrences.
    let mut clauses = Vec::new();
    if !retires
        && (authority_consumes_member_contract(interface)
            || authority_produces_member_contract(interface)
            || authority_exchanges_member_contract(interface))
    {
        for (produce, spec) in authority_checked_member_effects(interface) {
            let section = if produce {
                interface.resource_ensures()
            } else {
                interface.resource_requires()
            };
            let index = section
                .iter()
                .position(|clause| std::ptr::eq(clause, spec))
                .expect("selected member belongs to its resource section");
            clauses.push((produce, index, false));
        }
    }
    clauses.extend(plan.consumed.iter().map(|&index| (false, index, true)));
    clauses.extend(plan.produced.iter().map(|&index| (true, index, true)));
    if clauses.is_empty() {
        return Ok(Vec::new());
    }
    let consumed = transfer
        .consumed_inputs
        .iter()
        .filter_map(|checked| Some((checked.section_index?, &checked.fact)))
        .collect::<BTreeMap<_, _>>();
    let mut deferred = Vec::new();
    let mut populations = BTreeSet::new();
    for (produce, index, acquired) in clauses {
        let fact = if produce {
            produced.get(&index)
        } else {
            consumed.get(&index).copied()
        }
        .ok_or("population helper has no checked member transfer")?;
        let ResourceFact::Own(Resource::Composite { name, arguments }, quantity) = fact else {
            return Err("population helper has no checked member transfer".into());
        };
        let description = ResourceDescription::new(
            name.clone(),
            arguments.clone(),
            ResourceFieldSchema::new(vec![]).expect("empty schema"),
        );
        if acquired && !populations.insert(description.clone()) {
            return Err(format!(
                "a helper that acquires the control of {name}(...) supports one produced or consumed member"
            ));
        }
        let anchor = description
            .arguments()
            .pointer(0)
            .ok_or("population helper needs one pointer anchor")?
            .address();
        let mut events = post
            .population_effects
            .creation
            .clone()
            .ok_or("population helper lost its creation history")?;
        let caller_events = caller
            .population_effects
            .creation
            .as_ref()
            .ok_or("population helper lost its caller")?;
        if acquired && !suspended && !events.recognizes_population_authority(&description) {
            events = enter_acquired_population(
                &events,
                caller_events,
                caller.resources(),
                &transfer.caller_resources_after_requirements,
                fact.resource(),
                &description,
                assumptions,
            )
            .map_err(|refusal| {
                format!("locked helper population cannot enter the caller's proof: {refusal}")
            })?;
        }
        if produce
            && !events.recognizes_imported_population(&description)
            && (!matches!(anchor.offset.view(), OffsetView::Constant(0))
                || !(matches!(&anchor.base, AddressBase::Heap(_))
                    && post.memory().live_heap_block_size(anchor).is_some()
                    || anchor.base.is_local_block() && post.memory().has_block(&anchor.base)))
        {
            return Err("Requires live base storage for R(p)".into());
        }
        let exchange = MemberExchange {
            block: anchor.base.clone(),
            description,
            produce,
            quantity: quantity.as_ref().clone(),
            exclusive: interface
                .composite_resource_definition(name)
                .is_some_and(CompositeResourceDefinition::has_fixed_exclusive_memory),
        };
        if acquired && suspended {
            deferred.push(exchange);
            continue;
        }
        let next = if acquired {
            exchange.apply_acquired(&events, caller_events, assumptions)
        } else {
            exchange.apply(&events, assumptions)
        }
        .map_err(|refusal| format!("population helper member transition refused: {refusal}"))?;
        Arc::make_mut(&mut post.population_effects).creation = Some(next);
    }
    Ok(deferred)
}

pub(super) fn population_member_requirement(member: &ResourceSpec) -> String {
    let ResourceTerm::Composite {
        name, arguments, ..
    } = member.term()
    else {
        unreachable!("checked member effect")
    };
    let arguments = arguments
        .iter()
        .map(|argument| match argument {
            crate::kernel::SpecExpression::ProgramExpression(ProgramExpression::Variable(name)) => {
                name.to_string()
            }
            _ => "...".to_owned(),
        })
        .collect::<Vec<_>>()
        .join(", ");
    format!("{name}({arguments})")
}

/// The ledger effect uses the exact owner authenticated at call admission,
/// rather than evaluating an entry field expression a second time.
pub(super) fn checked_consumed_population_member<'a>(
    interface: &FunctionContractInterface,
    transfer: &'a FunctionResourceTransfer,
) -> Option<&'a ResourceFact> {
    let (produce, member) = authority_member_effect(interface)?;
    if produce {
        return None;
    }
    let index = interface
        .resource_requires()
        .iter()
        .position(|spec| std::ptr::eq(spec, member))?;
    transfer
        .consumed_inputs
        .iter()
        .find(|checked| checked.section_index == Some(index))
        .map(|checked| &checked.fact)
}

pub(super) fn checked_consumed_population_control<'a>(
    interface: &FunctionContractInterface,
    transfer: &'a FunctionResourceTransfer,
) -> Option<&'a ResourceFact> {
    let control = authority_consumed_control(interface)?;
    let index = interface
        .resource_requires()
        .iter()
        .position(|spec| std::ptr::eq(spec, control))?;
    transfer
        .consumed_inputs
        .iter()
        .find(|checked| checked.section_index == Some(index))
        .map(|checked| &checked.fact)
}

/// Select one explicit population member effect independently of ordinary
/// companion clauses. The resource planner still checks every companion;
/// the checked population exchange independently validates exact custody.
pub(super) fn authority_member_effect(
    interface: &FunctionContractInterface,
) -> Option<(bool, &ResourceSpec)> {
    if !interface.resource_constructors().is_empty() {
        return None;
    }
    let protected_families = authority_protected_families(interface);
    let mut effect = None;
    for (produce, clauses) in [
        (false, interface.resource_requires()),
        (true, interface.resource_ensures()),
    ] {
        for clause in clauses {
            let ResourceTerm::Composite { name, .. } = clause.term() else {
                continue;
            };
            if !protected_families.contains(name.as_str())
                || clause.role()
                    != if produce {
                        ResourceTransferRole::Produce
                    } else {
                        ResourceTransferRole::Consume
                    }
            {
                continue;
            }
            if effect.is_some() || !authority_member_quantity_admitted(interface, clause) {
                return None;
            }
            effect = Some((produce, clause));
        }
    }
    effect
}

/// Admit one unit exchange, or its two-anchor counterpart: two families
/// exchange one unit each at distinct anchors. Each explicit effect keeps its
/// own authority and custody check; no global count is used as ownership.
pub(super) fn authority_exchange_effects(
    interface: &FunctionContractInterface,
) -> Option<Vec<(bool, &ResourceSpec)>> {
    if !interface.resource_constructors().is_empty() {
        return None;
    }
    let families = authority_protected_families(interface);
    let select = |spec: &&ResourceSpec, role| {
        spec.role() == role
            && matches!(spec.term(), ResourceTerm::Composite { name, .. } if families.contains(name.as_str()))
    };
    let inputs = interface
        .resource_requires()
        .iter()
        .filter(|spec| select(spec, ResourceTransferRole::Consume))
        .collect::<Vec<_>>();
    let outputs = interface
        .resource_ensures()
        .iter()
        .filter(|spec| select(spec, ResourceTransferRole::Produce))
        .collect::<Vec<_>>();
    if inputs.len() != outputs.len() || !matches!(inputs.len(), 1 | 2) {
        return None;
    }
    fn parts(spec: &ResourceSpec) -> Option<(&str, &[crate::kernel::SpecExpression])> {
        match spec.term() {
            ResourceTerm::Composite {
                name, arguments, ..
            } => Some((name.as_str(), arguments.as_slice())),
            _ => None,
        }
    }
    let pairs = if inputs.len() == 1 {
        vec![(inputs[0], outputs[0])]
    } else {
        let (left_name, left_args) = parts(inputs[0])?;
        let (right_name, right_args) = parts(inputs[1])?;
        if left_name == right_name || left_args.first()? == right_args.first()? {
            return None;
        }
        // Match each family at the opposite anchor, preserving its remaining
        // arguments (the exact object identity in the pool transfer).
        let left_output = outputs.iter().copied().find(|output| {
            parts(output).is_some_and(|(name, args)| {
                name == left_name
                    && args.first() == right_args.first()
                    && args.get(1..) == left_args.get(1..)
            })
        })?;
        let right_output = outputs.iter().copied().find(|output| {
            parts(output).is_some_and(|(name, args)| {
                name == right_name
                    && args.first() == left_args.first()
                    && args.get(1..) == right_args.get(1..)
            })
        })?;
        vec![(inputs[0], right_output), (inputs[1], left_output)]
    };
    for (input, output) in pairs {
        let (left, a) = parts(input)?;
        let (right, b) = parts(output)?;
        let same_family_move =
            left == right && a.len() >= 2 && a.len() == b.len() && a[1..] == b[1..] && a[0] != b[0];
        let family_exchange = left != right && !a.is_empty() && !b.is_empty() && a[0] == b[0];
        if !(same_family_move || family_exchange)
            || input.quantity() != &ResourceQuantity::One
            || output.quantity() != &ResourceQuantity::One
            || !authority_member_quantity_admitted(interface, input)
            || !authority_member_quantity_admitted(interface, output)
        {
            return None;
        }
        for (family, arguments) in [(left, a), (right, b)] {
            if !interface.resource_requires().iter().any(|spec| {
            if spec.role() != ResourceTransferRole::Borrow
                || spec.access() != ResourceAccessMode::Own
                || spec.quantity() != &ResourceQuantity::One
                || spec.guard().is_some()
            { return false; }
            let matches = |term: &ResourceTerm| {
                matches!(term, ResourceTerm::PopulationAuthority { protected, population_arity, .. }
                    if population_arity.map_or(arguments.len() == 1, |arity| arity == arguments.len())
                    && matches!(protected.resource.term(), ResourceTerm::Composite { name, arguments: anchor, .. }
                        if name == family && anchor.first() == arguments.first()))
            };
            if matches(spec.term()) { return true; }
            let ResourceTerm::Composite { name, arguments: wrapper_args, .. } = spec.term() else { return false; };
            let Some(definition) = interface.composite_resource_definition(name) else { return false; };
            // Initially admit the ordinary one-argument control at this anchor.
            if wrapper_args.len() != 1 || definition.parameters().len() != 1 || wrapper_args[0] != arguments[0] { return false; }
            definition.contains().iter().any(|child| {
                child.access() == ResourceAccessMode::Own
                    && child.quantity() == &ResourceQuantity::One
                    && child.guard().is_none()
                    && matches!(child.term(), ResourceTerm::PopulationAuthority { protected, population_arity, .. }
                        if population_arity.map_or(arguments.len() == 1, |arity| arity == arguments.len())
                        && matches!(protected.resource.term(), ResourceTerm::Composite { name, arguments: anchor, .. }
                            if name == family && matches!(anchor.as_slice(), [crate::kernel::SpecExpression::ProgramExpression(ProgramExpression::Variable(parameter))] if parameter == definition.parameters()[0].binding_name())))
            })
        }) { return None; }
        }
    }
    Some(
        inputs
            .into_iter()
            .map(|spec| (false, spec))
            .chain(outputs.into_iter().map(|spec| (true, spec)))
            .collect(),
    )
}

/// Two independent unit births can return their two authority controls.
/// This is a bounded composition of existing initialization contracts, not a
/// rule for arbitrary population deltas or implicit authority creation.
pub(super) fn authority_two_control_births(
    interface: &FunctionContractInterface,
) -> Option<Vec<(bool, &ResourceSpec)>> {
    if !interface.resource_constructors().is_empty() {
        return None;
    }
    let families = authority_protected_families(interface);
    let is_member = |spec: &ResourceSpec| {
        matches!(spec.term(), ResourceTerm::Composite { name, .. }
            if families.contains(name.as_str()))
    };
    if interface
        .resource_requires()
        .iter()
        .any(|spec| is_member(spec) && spec.role() == ResourceTransferRole::Consume)
    {
        return None;
    }
    let members = interface
        .resource_ensures()
        .iter()
        .filter(|spec| is_member(spec) && spec.role() == ResourceTransferRole::Produce)
        .collect::<Vec<_>>();
    if members.len() != 2
        || members.iter().any(|member| {
            member.quantity() != &ResourceQuantity::One
                || member.instance_identity().is_some()
                || !authority_member_quantity_admitted(interface, member)
        })
    {
        return None;
    }
    // Normalize only the declared authorities of a unary control. The
    // resource planner and checked body authenticate its actual memory.
    let control = |spec: &ResourceSpec| {
        let ResourceTerm::Composite {
            name, arguments, ..
        } = spec.term()
        else {
            return None;
        };
        if spec.access() != ResourceAccessMode::Own
            || spec.quantity() != &ResourceQuantity::One
            || spec.guard().is_some()
            || !spec.resource_arguments().is_empty()
            || spec.instance_identity().is_some()
            || arguments.len() != 1
        {
            return None;
        }
        let definition = interface.composite_resource_definition(name)?;
        let [parameter] = definition.parameters() else {
            return None;
        };
        let mut scopes = Vec::new();
        for child in definition.contains() {
            let ResourceTerm::PopulationAuthority {
                protected,
                population_arity,
                ..
            } = child.term()
            else {
                continue;
            };
            let ResourceTerm::Composite {
                name,
                arguments: anchor,
                ..
            } = protected.resource.term()
            else {
                return None;
            };
            if child.access() != ResourceAccessMode::Own
                || child.quantity() != &ResourceQuantity::One
                || child.guard().is_some()
                || !child.resource_arguments().is_empty()
                || anchor.len() != 1
                || anchor[0].as_program()
                    != Some(&crate::kernel::program_expression::variable(
                        parameter.name(),
                    ))
            {
                return None;
            }
            scopes.push((name.clone(), *population_arity));
        }
        if scopes.is_empty() {
            return None;
        }
        scopes.sort();
        Some((arguments[0].clone(), scopes))
    };
    let inputs = interface
        .resource_requires()
        .iter()
        .filter_map(|spec| {
            (spec.role() == ResourceTransferRole::Consume)
                .then(|| control(spec))
                .flatten()
        })
        .collect::<Vec<_>>();
    let outputs = interface
        .resource_ensures()
        .iter()
        .filter_map(|spec| {
            (spec.role() == ResourceTransferRole::Produce)
                .then(|| control(spec))
                .flatten()
        })
        .collect::<Vec<_>>();
    if inputs.len() != 2 || outputs.len() != 2 || inputs[0].0 == inputs[1].0 {
        return None;
    }
    for member in &members {
        let ResourceTerm::Composite {
            name, arguments, ..
        } = member.term()
        else {
            return None;
        };
        let anchor = arguments.first()?;
        let scopes = &inputs.iter().find(|input| &input.0 == anchor)?.1;
        if !scopes.iter().any(|(family, arity)| {
            family == name && arity.map_or(arguments.len() == 1, |arity| arity == arguments.len())
        }) {
            return None;
        }
    }
    let ResourceTerm::Composite {
        arguments: left, ..
    } = members[0].term()
    else {
        return None;
    };
    let ResourceTerm::Composite {
        arguments: right, ..
    } = members[1].term()
    else {
        return None;
    };
    if left.first() == right.first() || !inputs.iter().all(|input| outputs.contains(input)) {
        return None;
    }
    // All other tracked clauses must be ordinary conserved owned borrows.
    let mut borrowed_inputs = Vec::new();
    let mut borrowed_outputs = Vec::new();
    for (incoming, clauses) in [
        (true, interface.resource_requires()),
        (false, interface.resource_ensures()),
    ] {
        for spec in clauses {
            if members.iter().any(|member| std::ptr::eq(spec, *member))
                || control(spec).is_some()
                    && spec.role()
                        == if incoming {
                            ResourceTransferRole::Consume
                        } else {
                            ResourceTransferRole::Produce
                        }
                || !matches!(
                    spec.family(),
                    ResourceFamily::Composite | ResourceFamily::PopulationAuthority
                )
            {
                continue;
            }
            if spec.role() != ResourceTransferRole::Borrow
                || spec.access() != ResourceAccessMode::Own
                || spec.quantity() != &ResourceQuantity::One
                || spec.guard().is_some()
                || !spec.resource_arguments().is_empty()
            {
                return None;
            }
            if incoming {
                borrowed_inputs.push(spec.term());
            } else {
                borrowed_outputs.push(spec.term());
            }
        }
    }
    borrowed_inputs.sort();
    borrowed_outputs.sort();
    if borrowed_inputs != borrowed_outputs {
        return None;
    }
    Some(members.into_iter().map(|member| (true, member)).collect())
}

/// A quantity exchange within one empty member family. The input partition
/// authenticates the whole consumed quantity, the return partition checks the
/// produced custody, and certification checks their net ledger change. This
/// is distinct from a unit move between populations.
pub(super) fn authority_quantity_exchange_effects(
    interface: &FunctionContractInterface,
) -> Option<Vec<(bool, &ResourceSpec)>> {
    if !interface.resource_constructors().is_empty() {
        return None;
    }
    let families = authority_protected_families(interface);
    let select = |spec: &&ResourceSpec, role| {
        spec.role() == role
            && matches!(spec.term(), ResourceTerm::Composite { name, .. } if families.contains(name.as_str()))
    };
    let mut inputs = interface
        .resource_requires()
        .iter()
        .filter(|spec| select(spec, ResourceTransferRole::Consume));
    let input = inputs.next()?;
    if inputs.next().is_some() {
        return None;
    }
    let mut outputs = interface
        .resource_ensures()
        .iter()
        .filter(|spec| select(spec, ResourceTransferRole::Produce));
    let output = outputs.next()?;
    if outputs.next().is_some() {
        return None;
    }
    let ResourceTerm::Composite {
        name: input_name, ..
    } = input.term()
    else {
        return None;
    };
    let ResourceTerm::Composite {
        name: output_name, ..
    } = output.term()
    else {
        return None;
    };
    if input_name != output_name
        || (!matches!(input.quantity(), ResourceQuantity::Count(_))
            && !matches!(output.quantity(), ResourceQuantity::Count(_)))
        || !authority_member_quantity_admitted(interface, input)
        || !authority_member_quantity_admitted(interface, output)
        || !interface
            .composite_resource_definition(input_name)?
            .contains()
            .is_empty()
    {
        return None;
    }
    Some(vec![(false, input), (true, output)])
}

pub(super) fn authority_checked_member_effects(
    interface: &FunctionContractInterface,
) -> Vec<(bool, &ResourceSpec)> {
    if let Some(effects) = authority_quantity_exchange_effects(interface)
        .or_else(|| authority_exchange_effects(interface))
        .or_else(|| authority_two_control_births(interface))
    {
        effects
    } else {
        authority_member_effect(interface).into_iter().collect()
    }
}

pub(super) fn authority_exchanges_member_contract(interface: &FunctionContractInterface) -> bool {
    (authority_quantity_exchange_effects(interface).is_some()
        || authority_exchange_effects(interface).is_some())
        && authority_member_companions_admitted(interface)
}

/// Identify consumed control custody separately from the one member effect.
/// Its returned clause may use an entry spelling such as `old(p->kid)`; exact
/// evaluated population identity is checked at the resource transfer boundary.
pub(super) fn authority_consumed_control(
    interface: &FunctionContractInterface,
) -> Option<&ResourceSpec> {
    let (produce, member) = authority_quantity_exchange_effects(interface)
        .and_then(|effects| effects.into_iter().find(|(produce, _)| !produce))
        .or_else(|| authority_member_effect(interface))?;
    if produce {
        return None;
    }
    let ResourceTerm::Composite {
        name: member_name, ..
    } = member.term()
    else {
        return None;
    };
    let mut selected = None;
    for clause in interface.resource_requires() {
        if clause.role() != ResourceTransferRole::Consume
            || clause.access() != ResourceAccessMode::Own
            || clause.quantity() != &ResourceQuantity::One
            || clause.guard().is_some()
        {
            continue;
        }
        let ResourceTerm::Composite { name, .. } = clause.term() else {
            continue;
        };
        let Some(definition) = interface.composite_resource_definition(name) else {
            continue;
        };
        if control_member_families(definition).any(|name| name == member_name) {
            if selected.is_some() {
                return None;
            }
            selected = Some(clause);
        }
    }
    selected
}

pub(super) fn authority_returned_control(
    interface: &FunctionContractInterface,
) -> Option<&ResourceSpec> {
    let consumed = authority_consumed_control(interface)?;
    let ResourceTerm::Composite {
        name: control_name, ..
    } = consumed.term()
    else {
        return None;
    };
    let mut returned = interface.resource_ensures().iter().filter(|clause| matches!(clause.term(), ResourceTerm::Composite { name, .. } if name == control_name));
    let clause = returned.next()?;
    if returned.next().is_some()
        || clause.role() != ResourceTransferRole::Produce
        || clause.access() != ResourceAccessMode::Own
        || clause.quantity() != &ResourceQuantity::One
        || !clause.resource_arguments().is_empty()
    {
        return None;
    }
    Some(clause)
}

pub(super) fn authority_preserves_resource_contract(interface: &FunctionContractInterface) -> bool {
    conserves_population_companions(interface, None)
}

/// Only a verified body can authorize the marked membership changes. All
/// other population-bearing clauses must still be conserved. Ordinary
/// companions go through the same resource partition as any other call.
fn conserves_population_companions(
    interface: &FunctionContractInterface,
    changes: Option<&summary_transfer::AcquiredMemberTransfers>,
) -> bool {
    if !interface.resource_constructors().is_empty() || guard_contract_refusal(interface).is_some()
    {
        return false;
    }
    let protected = authority_protected_families(interface);
    let acquired = &interface.resource_transfer_rule.acquired_members.families;
    let tracked = |spec: &ResourceSpec| match spec.term() {
        ResourceTerm::PopulationAuthority { .. } => true,
        ResourceTerm::Composite { name, .. } => {
            changes.is_none()
                || protected.contains(name.as_str())
                || acquired.contains(name)
                || spec_reaches_population(interface, spec)
        }
        _ => false,
    };
    let admitted = |spec: &&ResourceSpec| {
        spec.role() == ResourceTransferRole::Borrow
            && spec.access() == ResourceAccessMode::Own
            && (spec.quantity() == &ResourceQuantity::One
                || matches!(spec.term(), ResourceTerm::Composite { name, .. }
                    if (protected.contains(name.as_str()) || acquired.contains(name))
                        && authority_member_quantity_admitted(interface, spec)))
            && spec.guard().is_none()
            && spec.resource_arguments().is_empty()
    };
    let mut inputs = Vec::new();
    let mut outputs = Vec::new();
    for (section, changed, companions) in [
        (
            interface.resource_requires(),
            changes.map(|plan| &plan.consumed),
            &mut inputs,
        ),
        (
            interface.resource_ensures(),
            changes.map(|plan| &plan.produced),
            &mut outputs,
        ),
    ] {
        for (index, spec) in section.iter().enumerate() {
            if !changed.is_some_and(|indices| indices.contains(&index)) && tracked(spec) {
                companions.push(spec);
            }
        }
    }
    if !inputs.iter().all(admitted) || !outputs.iter().all(admitted) {
        return false;
    }
    inputs.sort_by_key(|spec| spec.term());
    outputs.sort_by_key(|spec| spec.term());
    inputs.len() == outputs.len()
        && inputs
            .iter()
            .zip(outputs)
            .all(|(left, right)| left.term() == right.term() && left.quantity() == right.quantity())
}

/// An assumed contract may preserve a ledger, but it has no body certificate
/// justifying population births or spends. Named occurrences must be borrowed
/// and returned with exactly the same identity and description as well.
pub(in crate::kernel) fn authority_preserves_assumed_resource_contract(
    interface: &FunctionContractInterface,
) -> bool {
    if !interface.resource_transfer_rule.guards.by_use.is_empty()
        || !authority_preserves_resource_contract(interface)
        || authority_protected_families(interface).is_empty()
            && interface
                .resource_transfer_rule
                .acquired_members
                .families
                .is_empty()
            && !interface
                .resource_requires()
                .iter()
                .any(|spec| spec.family() == ResourceFamily::Instance)
    {
        return false;
    }
    let named = |spec: &&ResourceSpec| spec.family() == ResourceFamily::Instance;
    let mut inputs = interface
        .resource_requires()
        .iter()
        .filter(named)
        .collect::<Vec<_>>();
    let mut outputs = interface
        .resource_ensures()
        .iter()
        .filter(named)
        .collect::<Vec<_>>();
    let admitted = |spec: &&ResourceSpec| {
        spec.role() == ResourceTransferRole::Borrow
            && spec.access() == ResourceAccessMode::Own
            && spec.quantity() == &ResourceQuantity::One
            && spec.guard().is_none()
    };
    if !inputs.iter().all(admitted) || !outputs.iter().all(admitted) {
        return false;
    }
    inputs.sort_by_key(|spec| spec.term());
    outputs.sort_by_key(|spec| spec.term());
    inputs.len() == outputs.len()
        && inputs.iter().zip(outputs).all(|(input, output)| {
            input.term() == output.term()
                && input.resource_arguments() == output.resource_arguments()
        })
}

/// Direct population-like companions remain conserved. A control wrapper's
/// own authority is moved by the checked call boundary; named instances and
/// memory clauses retain their ordinary resource validation.
pub(super) fn authority_member_companions_admitted(interface: &FunctionContractInterface) -> bool {
    let effects = authority_checked_member_effects(interface);
    let Some((_, member)) = effects.first() else {
        return false;
    };
    let ResourceTerm::Composite {
        name: member_name, ..
    } = member.term()
    else {
        return false;
    };
    let is_control = |spec: &ResourceSpec| {
        let ResourceTerm::Composite { name, .. } = spec.term() else {
            return false;
        };
        spec.access() == ResourceAccessMode::Own
            && spec.quantity() == &ResourceQuantity::One
            && spec.resource_arguments().is_empty()
            && interface
                .composite_resource_definition(name)
                .is_some_and(|definition| {
                    control_member_families(definition).any(|family| family == member_name)
                })
    };
    // The checked member exchange transfers its existing body resources.
    // Admitting a declared child here changes no child-population total; the
    // ordinary resource planner and verified body check the exact arguments.
    let is_member_body_transfer = |input: bool, spec: &ResourceSpec| {
        let ResourceTerm::Composite {
            name: child_name, ..
        } = spec.term()
        else {
            return false;
        };
        spec.access() == ResourceAccessMode::Own
            && spec.quantity() == &ResourceQuantity::One
            && spec.guard().is_none()
            && spec.resource_arguments().is_empty()
            && spec.role() == if input { ResourceTransferRole::Consume } else { ResourceTransferRole::Produce }
            && effects.iter().any(|(produce, member)| {
                if *produce != input { return false; }
                let ResourceTerm::Composite { name, .. } = member.term() else { return false; };
                interface.composite_resource_definition(name).is_some_and(|definition| {
                    definition.contains().iter().any(|child| {
                        child.access() == ResourceAccessMode::Own
                            && child.quantity() == &ResourceQuantity::One
                            && child.guard().is_none()
                            && child.resource_arguments().is_empty()
                            && matches!(child.term(), ResourceTerm::Composite { name, .. } if name == child_name)
                    })
                })
            })
    };
    let mut inputs = Vec::new();
    let mut outputs = Vec::new();
    for (input, clauses) in [
        (true, interface.resource_requires()),
        (false, interface.resource_ensures()),
    ] {
        for spec in clauses {
            if effects
                .iter()
                .any(|(_, member)| std::ptr::eq(spec, *member))
                || !matches!(
                    spec.family(),
                    ResourceFamily::Composite | ResourceFamily::PopulationAuthority
                )
            {
                continue;
            }
            if is_member_body_transfer(input, spec) {
                continue;
            }
            if is_control(spec) && spec.role() != ResourceTransferRole::Borrow {
                // A single-member effect or same-population quantity exchange
                // can replace control. A unit move borrows its authorities.
                if (effects.len() != 1 && authority_quantity_exchange_effects(interface).is_none())
                    || (input && spec.guard().is_some())
                {
                    return false;
                }
                continue;
            }
            if spec.role() != ResourceTransferRole::Borrow
                || spec.access() != ResourceAccessMode::Own
                || spec.quantity() != &ResourceQuantity::One
                || spec.guard().is_some()
                || !spec.resource_arguments().is_empty()
            {
                return false;
            }
            if input {
                inputs.push(spec);
            } else {
                outputs.push(spec);
            }
        }
    }
    inputs.sort_by_key(|spec| spec.term());
    outputs.sort_by_key(|spec| spec.term());
    inputs.len() == outputs.len()
        && inputs
            .iter()
            .zip(outputs)
            .all(|(left, right)| left.term() == right.term())
}

pub(super) fn authority_member_quantity_admitted(
    interface: &FunctionContractInterface,
    member: &ResourceSpec,
) -> bool {
    if member.access() != ResourceAccessMode::Own
        || member.guard().is_some()
        || !member.resource_arguments().is_empty()
    {
        return false;
    }
    if member.quantity() == &ResourceQuantity::One {
        return true;
    }
    let ResourceTerm::Composite { name, .. } = member.term() else {
        return false;
    };
    // Several identical members cannot each own the same private body.
    matches!(member.quantity(), ResourceQuantity::Count(_))
        && interface
            .composite_resource_definition(name)
            .is_some_and(|definition| definition.contains().is_empty())
}

pub(super) fn authority_consumes_member_contract(interface: &FunctionContractInterface) -> bool {
    authority_member_effect(interface).is_some_and(|(produce, _)| !produce)
        && authority_member_companions_admitted(interface)
}

/// Standalone claim certification must check wildcard and paired consumptions even
/// when its only output claim is the borrowed authority. Merely retaining
/// that output does not establish the consumed member's ledger transition.
pub(in crate::kernel) fn check_wildcard_consumption_at_return(
    entry: &ExecutionState,
    exit: &ExecutionState,
    interface: &FunctionContractInterface,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Result<(), RuntimeError>> {
    if authority_quantity_exchange_effects(interface).is_some()
        && authority_member_companions_admitted(interface)
    {
        return check_quantity_exchange_at_return(entry, exit, interface, assumptions, budget);
    }
    if !(authority_consumes_member_contract(interface)
        || authority_exchanges_member_contract(interface))
    {
        return Ok(Ok(()));
    }
    for (_, member) in authority_checked_member_effects(interface)
        .into_iter()
        .filter(|(produce, _)| !produce)
    {
        let paired = authority_exchange_effects(interface).is_some();
        let ResourceTerm::Composite {
            name: member_name, ..
        } = member.term()
        else {
            continue;
        };
        // A member argument may read a field inside a folded entry instance,
        // which this exit check cannot open. The proof's own import of that
        // family then identifies the governed population, when it is unique.
        let (description, quantity) = match evaluate_function_resource_spec_with_entry(
            entry,
            entry,
            member,
            assumptions,
            budget,
        )? {
            Ok(ResourceFact::Own(Resource::Composite { name, arguments }, quantity)) => (
                ResourceDescription::new(
                    name.clone(),
                    arguments,
                    ResourceFieldSchema::new(vec![]).expect("empty schema"),
                ),
                quantity,
            ),
            Ok(_) => continue,
            Err(error) => {
                let imported = exit
                    .population_effects
                    .creation
                    .as_ref()
                    .map(|events| events.imported_populations_of_family(member_name))
                    .unwrap_or_default();
                let (ResourceQuantity::One, [description]) =
                    (member.quantity(), imported.as_slice())
                else {
                    return Ok(Err(error));
                };
                (
                    description.clone(),
                    Box::new(crate::kernel::StoredMachineTerm::from(1)),
                )
            }
        };
        // A declared consumption under an authority this proof holds is a
        // death the caller applies, so the body must have recorded it with a
        // checked spend. Otherwise a returned control could state its counter
        // equation before a death the caller then applies.
        let governed = exit
            .population_effects
            .creation
            .as_ref()
            .and_then(|events| events.governing_authority(&description))
            .is_some();
        if !governed && !paired {
            continue;
        }
        // A population entered by a typed lock in this body is checked by
        // `check_population_changes_at_return`, which reads its change
        // after unlock has returned the authority to the escrow.
        if let (Some(before), Some(after)) = (
            entry.population_effects.creation.as_ref(),
            exit.population_effects.creation.as_ref(),
        ) && after.imported_since(before, &description)
        {
            continue;
        }
        let zero = |term: crate::kernel::MachineOperandView<'_>| {
            let zero = crate::kernel::KernelTerm::int32_literal(0);
            term.word32_constant() == Some(0)
                || crate::kernel::quantity_comparison_holds_views(
                    assumptions,
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    [term, crate::kernel::MachineOperandView::Shared(&zero)],
                )
        };
        let delta = exit
            .population_effects
            .creation
            .as_ref()
            .and_then(|events| events.imported_member_delta_since_entry(&description));
        let quantity = quantity.operand_view();
        let consumed = (zero(quantity)
            && delta
                .as_ref()
                .is_none_or(|(_, actual)| zero(actual.operand_view())))
            || delta.is_some_and(|(produce, actual_quantity)| {
                !produce
                    && (crate::kernel::machine_operand_syntax_cmp(
                        actual_quantity.operand_view(),
                        quantity,
                    )
                    .is_eq()
                        || crate::kernel::quantity_comparison_holds_views(
                            assumptions,
                            MachineIntegerType::Int32,
                            CompareRelation::Equal,
                            [actual_quantity.operand_view(), quantity],
                        ))
            });
        if !consumed {
            return Ok(Err(RuntimeError::FunctionContract(format!(
                "Requires consumes {}",
                population_member_requirement(member)
            ))));
        }
    }
    Ok(Ok(()))
}

/// Check the net effect of a same-population quantity exchange. Both custody
/// partitions are checked separately; this compares only the authenticated
/// ledger delta and never turns a population count into owned members.
pub(super) fn check_quantity_exchange_at_return(
    entry: &ExecutionState,
    exit: &ExecutionState,
    interface: &FunctionContractInterface,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Result<(), RuntimeError>> {
    let effects = authority_quantity_exchange_effects(interface).expect("quantity exchange");
    let Some(values) = interface
        .parameters()
        .iter()
        .map(|parameter| {
            entry
                .locals()
                .get(parameter.binding_name())
                .map(|value| value.clone().into_native())
        })
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(Err(RuntimeError::FunctionContract(
            "quantity exchange lost its entry argument bindings".into(),
        )));
    };
    // A function exit has discarded its C locals. Use the same contract-only
    // parameter views as ordinary boundary evaluation, retaining the entry
    // memory for old(...) and never treating these read views as custody.
    let entry_view = with_contract_interface_argument_views(entry, interface, &values);
    let exit_view = with_contract_interface_argument_views(exit, interface, &values);
    let mut members = Vec::with_capacity(2);
    for (produce, spec) in effects {
        let state = if produce { &exit_view } else { &entry_view };
        match evaluate_function_resource_spec_with_entry(
            &entry_view,
            state,
            spec,
            assumptions,
            budget,
        )? {
            Ok(fact) => members.push(fact),
            Err(error) => return Ok(Err(error)),
        }
    }
    if let Some(input) = entry
        .resources()
        .directly_supporting_fact(&members[0], assumptions)
    {
        members[0] = ResourceFact::own_quantity(
            input.resource().clone(),
            members[0]
                .owned_quantity_stored()
                .expect("owned input")
                .clone(),
        );
    }
    let [input, output] = members.as_slice() else {
        unreachable!("one input and one output")
    };
    let matches = match (input, output) {
        (
            ResourceFact::Own(Resource::Composite { name, arguments }, consumed),
            ResourceFact::Own(
                Resource::Composite {
                    name: output_name,
                    arguments: output_arguments,
                },
                produced,
            ),
        ) if name == output_name
            && arguments.len() == output_arguments.len()
            && arguments
                .roots()
                .zip(output_arguments.roots())
                .all(|(left, right)| {
                    crate::kernel::resource_field_roots_proven_equal(left, right, assumptions)
                }) =>
        {
            let description = ResourceDescription::new(
                name.clone(),
                arguments.clone(),
                ResourceFieldSchema::new(vec![]).expect("empty schema"),
            );
            exit.population_effects
                .creation
                .as_ref()
                .and_then(|events| events.imported_member_delta_since_entry(&description))
                .is_some_and(|(produce, actual)| {
                    use crate::kernel::{KernelTerm, MachineBinaryOp};
                    let int32 = MachineIntegerType::Int32;
                    let root = |view| KernelTerm::written_machine_operand_view(int32, view);
                    let actual = if produce {
                        root(actual.operand_view())
                    } else {
                        KernelTerm::machine_binary_shared(
                            int32,
                            MachineBinaryOp::Subtract,
                            [KernelTerm::int32_literal(0), root(actual.operand_view())],
                        )
                    };
                    let expected = KernelTerm::machine_binary_shared(
                        int32,
                        MachineBinaryOp::Subtract,
                        [root(produced.operand_view()), root(consumed.operand_view())],
                    );
                    crate::kernel::quantity_comparison_holds_views(
                        assumptions,
                        int32,
                        CompareRelation::Equal,
                        [
                            crate::kernel::MachineOperandView::Shared(&actual),
                            crate::kernel::MachineOperandView::Shared(&expected),
                        ],
                    )
                })
        }
        _ => false,
    };
    if matches {
        Ok(Ok(()))
    } else {
        Ok(Err(RuntimeError::FunctionContract(
            "consumes/produces member quantities do not establish the declared net population change".into()
        )))
    }
}

pub(super) fn authority_produces_member_contract(interface: &FunctionContractInterface) -> bool {
    (authority_member_effect(interface).is_some_and(|(produce, _)| produce)
        && authority_member_companions_admitted(interface))
        || authority_two_control_births(interface).is_some()
}

pub(super) fn authority_final_release_contract(interface: &FunctionContractInterface) -> bool {
    authority_consumes_member_contract(interface)
        && authority_consumed_control(interface).is_some()
        && authority_returned_control(interface).is_none()
}

pub(super) fn authority_conditional_release_contract(
    interface: &FunctionContractInterface,
) -> bool {
    authority_returned_control(interface).is_some_and(|returned| returned.guard().is_some())
}

pub(super) fn authority_release_retires_control(
    entry: &ExecutionState,
    post: &ExecutionState,
    interface: &FunctionContractInterface,
    checked_control: Option<&ResourceFact>,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Result<bool, RuntimeError>> {
    if authority_final_release_contract(interface) {
        return Ok(Ok(true));
    }
    if !authority_conditional_release_contract(interface) {
        return Ok(Ok(false));
    }
    let mut named_views = Vec::new();
    for named in interface
        .resource_requires()
        .iter()
        .filter(|spec| spec.is_instance())
    {
        let fact = match evaluate_function_resource_spec_with_entry(
            entry,
            entry,
            named,
            assumptions,
            budget,
        )? {
            Ok(fact) => fact,
            Err(error) => return Ok(Err(error)),
        };
        let Some(owned) = entry
            .resources()
            .directly_supporting_fact(&fact, assumptions)
            .filter(|fact| fact.is_own())
        else {
            continue;
        };
        if let Some(ranges) = matched_instance_body_ownership(
            owned,
            interface.composite_resource_definitions(),
            entry,
            assumptions,
        ) {
            named_views.extend(
                ranges
                    .into_iter()
                    .map(|range| ResourceFact::View(Resource::Memory(range))),
            );
        }
    }
    let argument_entry = entry
        .clone()
        .with_resource_context(entry.resources().clone().unchecked_with_facts(named_views));
    let control = authority_consumed_control(interface).expect("checked conditional input control");
    let selected = if let Some(checked) = checked_control {
        checked.clone()
    } else {
        match evaluate_function_resource_spec_with_entry(
            &argument_entry,
            &argument_entry,
            control,
            assumptions,
            budget,
        )? {
            Ok(selected) => selected,
            Err(error) => return Ok(Err(error)),
        }
    };
    let frontier = ResourceContext::new_with_equalities(assumptions).unchecked_with_fact(selected);
    let read_entry = match checked_contract_control_read_state(
        &argument_entry,
        &frontier,
        interface,
        assumptions,
    ) {
        Ok(read_entry) => read_entry,
        Err(error) => return Ok(Err(error)),
    };
    resource_spec_guard_is_active(
        &read_entry,
        post,
        authority_returned_control(interface).expect("checked conditional control"),
        assumptions,
        budget,
    )
    .map(|result| result.map(|returned| !returned))
}

/// The anchors written in the contract's own `authority(...)` clauses, by the
/// family they govern.
pub(super) fn direct_authority_anchors(
    interface: &FunctionContractInterface,
) -> BTreeMap<&str, BTreeSet<&SpecExpression>> {
    let mut anchors = BTreeMap::<_, BTreeSet<_>>::new();
    for clause in interface.resource_requires() {
        crate::instrumentation::record_deterministic_work(1);
        if let ResourceTerm::PopulationAuthority { protected, .. } = clause.term()
            && let ResourceTerm::Composite {
                name, arguments, ..
            } = protected.resource.term()
        {
            let family = anchors.entry(name.as_str()).or_default();
            family.extend(arguments.first());
        }
    }
    anchors
}

/// Whether each named member the contract takes or gives is written under the
/// anchor of the authority it comes with. The body counts only the members it
/// names so, while a caller may pass equal pointers for two names.
fn named_members_name_their_authority(interface: &FunctionContractInterface) -> bool {
    let anchors = direct_authority_anchors(interface);
    anchors.is_empty()
        || interface
            .resource_requires()
            .iter()
            .chain(interface.resource_ensures())
            .filter(|clause| clause.role() != ResourceTransferRole::Borrow)
            .all(|clause| {
                crate::instrumentation::record_deterministic_work(1);
                let ResourceTerm::Instance { resource, .. } = clause.term() else {
                    return true;
                };
                let ResourceTerm::Composite {
                    name, arguments, ..
                } = resource.as_ref()
                else {
                    return true;
                };
                anchors.get(name.as_str()).is_none_or(|anchors| {
                    arguments
                        .first()
                        .is_some_and(|anchor| anchors.contains(anchor))
                })
            })
}

pub(super) fn authority_supports_resource_contract(interface: &FunctionContractInterface) -> bool {
    if !interface.resource_constructors().is_empty()
        || !named_members_name_their_authority(interface)
    {
        return false;
    }
    if preserves_mutex_protocols(interface) || guard_contract_refusal(interface).is_some() {
        return conserves_population_companions(
            interface,
            Some(&interface.resource_transfer_rule.acquired_members),
        );
    }
    let plan = &interface.resource_transfer_rule.acquired_members;
    if !plan.shared_controls.is_empty() {
        // Only an explicit unit of a payload carried by the loan may
        // cross this boundary. Other managed resources stay out of it.
        return interface.resource_requires().iter().chain(interface.resource_ensures()).all(|spec| {
            spec.instance_access() == crate::kernel::InstanceAccess::Shared
            || population_reach(interface,spec) != PopulationReach::Managed
            || (matches!(spec.term(), ResourceTerm::Composite {name,..} if plan.shared_controls.contains(name))
                && spec.guard().is_none() && spec.quantity()==&ResourceQuantity::One
                && spec.access()==ResourceAccessMode::Own && spec.role()!=ResourceTransferRole::Borrow)
        });
    }
    // A verified helper can move existing members into returned owners.
    // Without authority it cannot spend the last member. The body checks
    // the actual quantities and the call ledger checks custody.
    let reach = |section: &[ResourceSpec]| {
        section
            .iter()
            .map(|spec| population_reach(interface, spec))
            .max()
            .unwrap_or(PopulationReach::None)
    };
    if reach(interface.resource_requires()) != PopulationReach::Managed
        && reach(interface.resource_ensures()) == PopulationReach::Members
    {
        return true;
    }
    authority_preserves_resource_contract(interface)
        || authority_consumes_member_contract(interface)
        || authority_produces_member_contract(interface)
        || authority_final_release_contract(interface)
        || authority_exchanges_member_contract(interface)
}
