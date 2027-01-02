//! The blocks that the folds a call returns can own.
//!
//! A returned fold whose case is not known has no definite allocation, so a
//! consumed block that a case would own is not known to be freed.

use super::*;
use crate::persistent::PersistentMap;

/// Where a block starts, and how large it is if that can be read. A size may
/// be a value of the case the fold is in, or be kept in the block itself.
type OwnedBlock = (Pointer, Option<AllocationSize>);

/// What a matched fold may be: its definition and the arms its model leaves
/// under `assumptions`.
fn matched_fold<'a>(
    instance: &ResourceInstance,
    definitions: &'a [CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> Option<(&'a CompositeResourceDefinition, Vec<&'a ResourceMatchArm>)> {
    let definition = composite_definition(definitions, instance.name())?;
    let matched = definition.matched.as_ref()?;
    if !definition.may_own_allocation() {
        return None;
    }
    let arms = match selected_instance_match_arm(instance, definition, definitions, assumptions) {
        Ok((arm, _)) => vec![arm],
        Err(_) => {
            let model = instance.fields().get(matched.field_index);
            let possible = match model {
                Some(crate::kernel::ResourceFieldValue::Algebraic(model)) => {
                    match decide_resource_model_arm(model, assumptions) {
                        ResourceModelArmDecision::Selected(selection) => {
                            Some(vec![selection.variant().to_owned()])
                        }
                        ResourceModelArmDecision::Possible(possible) => Some(possible),
                        ResourceModelArmDecision::Open => None,
                    }
                }
                _ => None,
            };
            let left = |arm: &&ResourceMatchArm| {
                possible
                    .as_ref()
                    .is_none_or(|possible| possible.contains(&arm.variant))
            };
            matched.arms.iter().filter(left).collect()
        }
    };
    Some((definition, arms))
}

fn composite_definition<'a>(
    definitions: &'a [CompositeResourceDefinition],
    name: &str,
) -> Option<&'a CompositeResourceDefinition> {
    definitions
        .binary_search_by(|definition| definition.name().cmp(name))
        .ok()
        .map(|index| &definitions[index])
}

/// The allocations that `folds` own, in one of the cases their definitions
/// leave open, except at null, read at `state`: at a parameter of the fold, or
/// at a pointer in a cell it owns, such as `b->cell`. A resource a fold owns is
/// read as part of it. A family is not opened again below itself for what its
/// cells hold. The work is the clauses of the definitions read, each once for a
/// fold and its arguments.
pub(in crate::kernel) fn blocks_of_folds<'a>(
    folds: impl IntoIterator<Item = &'a ResourceFact>,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Vec<OwnedBlock> {
    let mut blocks = Vec::new();
    let folds = folds.into_iter().filter(|fact| fact.is_own());
    for fact in folds {
        let (name, written, instance) = match fact.resource() {
            Resource::Composite { name, arguments } => (name.as_str(), arguments, None),
            Resource::Instance(instance) => (instance.name(), instance.arguments(), Some(instance)),
            _ => continue,
        };
        if !composite_definition(definitions, name)
            .is_some_and(CompositeResourceDefinition::may_own_allocation)
        {
            continue;
        }
        let arguments: Vec<_> = written
            .iter()
            .map(|argument| argument.as_program_value().cloned())
            .collect();
        let arms = instance
            .and_then(|instance| matched_fold(instance, definitions, assumptions))
            .map(|(_, arms)| arms);
        let inside = Some(PersistentMap::default());
        let Some(definition) = composite_definition(definitions, name) else {
            continue;
        };
        let mut pending: Vec<OwnedFold<'_>> = vec![OwnedFold {
            name: definition.name(),
            arguments,
            arms,
            inside: inside.clone(),
            instance: instance.map(|instance| (0, instance.clone())),
        }];
        if instance.is_some() {
            let (owned, matched) = instance_body_and_matched_children(
                fact,
                definitions,
                state,
                assumptions,
                None,
                &mut None,
            );
            for (place, child) in matched.iter().enumerate() {
                if let Resource::Instance(child) = child.resource()
                    && let Some(definition) = composite_definition(definitions, child.name())
                {
                    let arguments = child
                        .arguments()
                        .iter()
                        .map(|argument| argument.as_program_value().cloned())
                        .collect();
                    let arms = matched_fold(child, definitions, assumptions).map(|(_, arms)| arms);
                    pending.push(OwnedFold {
                        name: definition.name(),
                        arguments,
                        arms,
                        inside: inside.clone(),
                        instance: Some((place + 1, child.clone())),
                    });
                }
            }
            for owned in owned {
                if let Some((pointer, bytes)) = owned.allocation_size() {
                    blocks.push((pointer.clone(), Some(bytes)));
                } else if let Resource::Composite { name, arguments } = owned.resource()
                    && owned.is_own()
                    && let Some(definition) = composite_definition(definitions, name)
                {
                    let arguments = arguments
                        .iter()
                        .map(|argument| argument.as_program_value().cloned())
                        .collect();
                    pending.push(OwnedFold {
                        name: definition.name(),
                        arguments,
                        arms: None,
                        inside: inside.clone(),
                        instance: None,
                    });
                }
            }
        }
        let mut read = BTreeSet::new();
        while let Some(OwnedFold {
            name,
            arguments,
            arms,
            mut inside,
            instance,
        }) = pending.pop()
        {
            // Two named resources may be alike in all but their case.
            let named = instance.as_ref().map(|(place, _)| *place);
            let Some(definition) = composite_definition(definitions, name).filter(|definition| {
                definition.may_own_allocation()
                    && arguments.iter().any(Option::is_some)
                    && read.insert((name, arguments.clone(), named))
            }) else {
                continue;
            };
            let arms = arms.unwrap_or_else(|| {
                let matched = definition.matched.iter();
                matched.flat_map(|matched| &matched.arms).collect()
            });
            if let Some(families) = &mut inside {
                if families.contains_key(name) {
                    inside = None;
                } else {
                    families.insert(name, ());
                }
            }
            read_fold(
                definition,
                arguments,
                arms,
                (inside, instance.map(|(_, instance)| instance)),
                (state, assumptions),
                &mut blocks,
                &mut pending,
            );
        }
    }
    blocks
}

/// A resource a fold owns.
struct OwnedFold<'a> {
    name: &'a str,
    /// Those that are values of the fold's parameters.
    arguments: Vec<Option<ProgramValue>>,
    /// The arms it may be in, if they are known.
    arms: Option<Vec<&'a ResourceMatchArm>>,
    /// The families around it, if what its cells hold is to be read.
    inside: Option<PersistentMap<&'a str, ()>>,
    /// The resource it is the body of, if its fields are known, and which of
    /// those in one fold it is.
    instance: Option<(usize, ResourceInstance)>,
}

/// `state` with the parameters of a fold bound to its arguments.
fn at_arguments(
    definition: &CompositeResourceDefinition,
    values: &[Option<ProgramValue>],
    state: &ExecutionState,
) -> ExecutionState {
    let mut evaluation = ExecutionState::at_state(state);
    for (parameter, value) in definition.parameters.iter().zip(values) {
        if let Some(value) = value {
            evaluation.locals.set_typed(
                parameter.binding_name().clone(),
                value.clone(),
                parameter.program_type(),
            );
        }
    }
    evaluation
}

/// What the facts of `definition` say a witness is: the witness of
/// `cell == witness + 1` is `cell - 1`. One entry for each side of an equality
/// that names a witness, each fact read once.
fn stated_witnesses(
    definition: &CompositeResourceDefinition,
) -> Vec<(&ProgramParameter, SpecExpression)> {
    if definition.witnesses().is_empty() {
        return Vec::new();
    }
    let witnesses: BTreeMap<_, _> = definition
        .witnesses()
        .iter()
        .map(|witness| (witness.binding_name(), witness))
        .collect();
    let mut stated = Vec::new();
    let mut facts: Vec<_> = definition.facts().iter().rev().collect();
    while let Some(fact) = facts.pop() {
        crate::instrumentation::record_deterministic_work(1);
        match fact {
            SpecProposition::And(left, right) => facts.extend([&**right, &**left]),
            SpecProposition::Comparison {
                left,
                operator: ComparisonOperator::Equal,
                right,
            } => {
                // Pointers with one address are one pointer to a fact.
                let pointers = operand_of_address(left).zip(operand_of_address(right));
                let (left, right) = match &pointers {
                    Some((left, right)) => (left, right),
                    None => (left, right),
                };
                for (side, other) in [(left, right), (right, left)] {
                    if let Some((name, value)) = solved_for_a_variable(side, other)
                        && let Some(witness) = witnesses.get(name)
                    {
                        stated.push((*witness, value));
                    }
                }
            }
            _ => {}
        }
    }
    stated
}

/// The `pointer` of `address(pointer)`, or of another cast to an unsigned word.
fn operand_of_address(word: &SpecExpression) -> Option<SpecExpression> {
    match word {
        SpecExpression::Cast(operand, ProgramType::UInt64) => Some((**operand).clone()),
        SpecExpression::ProgramExpression(ProgramExpression::Cast {
            expression,
            target_type: ProgramType::UInt64,
            ..
        }) => Some(SpecExpression::ProgramExpression((**expression).clone())),
        _ => None,
    }
}

/// The variable `side` is, or is a constant number of bytes from, and its value
/// when `side` equals `other`.
fn solved_for_a_variable<'a>(
    mut side: &'a SpecExpression,
    other: &SpecExpression,
) -> Option<(&'a BindingName, SpecExpression)> {
    fn is_constant(count: &SpecExpression) -> bool {
        match count {
            SpecExpression::Value(_)
            | SpecExpression::ProgramExpression(ProgramExpression::Value(_)) => true,
            SpecExpression::Negate(count) => is_constant(count),
            SpecExpression::Subtract(left, right) => is_constant(left) && is_constant(right),
            _ => false,
        }
    }
    let mut back = Vec::new();
    while let SpecExpression::PointerOffset {
        pointer,
        elements,
        byte_width,
    } = side
        && is_constant(elements)
    {
        back.push((elements, *byte_width));
        side = pointer;
    }
    let SpecExpression::ProgramExpression(ProgramExpression::Variable(name)) = side else {
        return None;
    };
    let value = back
        .into_iter()
        .fold(other.clone(), |pointer, (elements, byte_width)| {
            SpecExpression::PointerOffset {
                pointer: Box::new(pointer),
                elements: Box::new(SpecExpression::Subtract(
                    Box::new(SpecExpression::int32_literal(0)),
                    elements.clone(),
                )),
                byte_width,
            }
        });
    Some((name, value))
}

/// Adds the memory that `clauses`, of `definition`, own to what `evaluation`
/// holds, and binds the witnesses that its facts give there. Each clause is read
/// again only after a witness was bound.
fn hold_cells_and_bind_witnesses<'a>(
    definition: &CompositeResourceDefinition,
    evaluation: &mut ExecutionState,
    clauses: impl Iterator<Item = &'a ResourceSpec>,
    assumptions: &PureFactContext,
) {
    let mut clauses: Vec<_> = clauses.collect();
    let mut stated = stated_witnesses(definition);
    loop {
        clauses.retain(|clause| {
            crate::instrumentation::record_deterministic_work(1);
            if !matches!(clause.term(), ResourceTerm::Memory(_)) {
                return false;
            }
            let Ok(Ok(cells)) = evaluate_function_resource_spec(
                evaluation,
                clause,
                assumptions,
                &mut ExecutionBudget::beside_live_state(),
            ) else {
                return true;
            };
            let held = evaluation.resources.clone();
            evaluation.resources = held.unchecked_with_facts([cells]);
            false
        });
        // A witness is the pointer its `where` clause equates it with, which
        // may be in one of those cells. Each round binds one or is the last.
        if !bind_stated_witnesses(&mut stated, evaluation, assumptions) {
            break;
        }
    }
}

/// Binds each witness in `stated` whose value can be read at `evaluation`, and
/// drops its entries. Whether there was one.
fn bind_stated_witnesses(
    stated: &mut Vec<(&ProgramParameter, SpecExpression)>,
    evaluation: &mut ExecutionState,
    assumptions: &PureFactContext,
) -> bool {
    let mut any = false;
    stated.retain(|(witness, value)| {
        crate::instrumentation::record_deterministic_work(1);
        if evaluation.locals.get(witness.binding_name()).is_some() {
            return false;
        }
        let Some(value) = clause_argument(evaluation, value, assumptions) else {
            return true;
        };
        // An integer cast to a word is not a pointer witness's value.
        if value.pointer().is_none() && matches!(witness.program_type(), ProgramType::Pointer(_)) {
            return false;
        }
        evaluation.locals.set_typed(
            witness.binding_name().clone(),
            value,
            witness.program_type(),
        );
        any = true;
        false
    });
    any
}

/// Allocations filed by the class of their address, so that asking whether a
/// block is one of them does not read them all.
pub(in crate::kernel) struct AllocationsByAddress(BTreeMap<u64, Vec<OwnedBlock>>);

impl AllocationsByAddress {
    pub(in crate::kernel) fn new(
        allocations: impl IntoIterator<Item = OwnedBlock>,
        assumptions: &PureFactContext,
    ) -> Self {
        let mut filed = BTreeMap::<_, Vec<_>>::new();
        for allocation in allocations {
            let class = assumptions.address_class(allocation.0.address());
            filed.entry(class).or_default().push(allocation);
        }
        Self(filed)
    }

    /// Whether one of them is known to be the allocation at `pointer`. If either
    /// size is unknown, the address alone tells.
    pub(in crate::kernel) fn contain(
        &self,
        pointer: &Address,
        size: Option<&AllocationSize>,
        assumptions: &PureFactContext,
    ) -> bool {
        let same_address = self.0.get(&assumptions.address_class(pointer));
        same_address.into_iter().flatten().any(|(filed, bytes)| {
            crate::instrumentation::record_deterministic_work(1);
            match (bytes, size) {
                (Some(bytes), Some(size)) => matches!(
                    allocation_continuity(filed.address(), bytes, pointer, size, assumptions),
                    AllocationContinuity::Same
                ),
                _ => pointers_proven_equal_for_memory_resolution(
                    filed.address(),
                    pointer,
                    assumptions,
                ),
            }
        })
    }
}

/// The value of an argument of a held fold's clause, without what it needs, such
/// as that `n * 8` is in range: only the code that made the fold need know that.
fn clause_argument(
    evaluation: &ExecutionState,
    argument: &SpecExpression,
    assumptions: &PureFactContext,
) -> Option<ProgramValue> {
    let mut budget = ExecutionBudget::beside_live_state();
    let paths = crate::kernel::spec::evaluate_resource_child_argument_paths(
        evaluation,
        argument,
        assumptions,
        &BTreeMap::new(),
        &BTreeMap::new(),
        &mut budget,
    )
    .ok()?;
    let mut values = paths.into_iter().filter_map(|path| match path.outcome {
        ExpressionOutcome::Value(value) => Some(value.native().into_owned()),
        _ => None,
    });
    values.next().filter(|_| values.next().is_none())
}

/// The block that a held fold's `allocation(pointer, bytes)` clause names.
/// `None` if its start cannot be read.
fn allocation_clause(
    evaluation: &ExecutionState,
    arguments: &[SpecExpression],
    assumptions: &PureFactContext,
) -> Option<OwnedBlock> {
    let [pointer, bytes] = arguments else {
        return None;
    };
    let Some(ProgramValue::Pointer(pointer)) = clause_argument(evaluation, pointer, assumptions)
    else {
        return None;
    };
    let bytes = clause_argument(evaluation, bytes, assumptions)
        .and_then(|bytes| AllocationSize::from_value(ExecutionValue::Native(bytes)));
    Some((pointer, bytes))
}

/// Adds what one fold owns at its parameters: allocations to `blocks`, and
/// resources to `pending`. With `inside`, what it owns at pointers in its own
/// cells too.
fn read_fold<'a>(
    definition: &'a CompositeResourceDefinition,
    values: Vec<Option<ProgramValue>>,
    arms: Vec<&'a ResourceMatchArm>,
    (inside, instance): (Option<PersistentMap<&'a str, ()>>, Option<ResourceInstance>),
    (state, assumptions): (&ExecutionState, &PureFactContext),
    blocks: &mut Vec<OwnedBlock>,
    pending: &mut Vec<OwnedFold<'a>>,
) {
    let position = |argument: &SpecExpression| match argument {
        SpecExpression::ProgramExpression(ProgramExpression::Variable(name)) => definition
            .parameters
            .iter()
            .position(|parameter| parameter.binding_name() == name),
        _ => None,
    };
    let passed = |arguments: &[SpecExpression]| -> Vec<_> {
        arguments
            .iter()
            .map(|argument| position(argument).and_then(|at| values.get(at)?.clone()))
            .collect()
    };
    // The fold is held, so what its clauses need was shown when it was made: a
    // read of a cell does not look through what the body owns.
    let assumptions = &assumptions
        .clone()
        .allow_symbolic_contract_loads()
        .assume_entry_clause_spans()
        .assume_held_resource_domains();
    let with_fields = instance
        .as_ref()
        .and_then(|instance| instance_body_evaluation(state, instance, definition).ok());
    let mut evaluation = with_fields.unwrap_or_else(|| at_arguments(definition, &values, state));
    // A fold whose condition is known to be false owns nothing.
    if definition.condition.as_ref().is_some_and(|condition| {
        evaluate_guarded_contract_condition(
            condition,
            &evaluation,
            assumptions,
            &mut ExecutionBudget::beside_live_state(),
        ) == Some(false)
    }) {
        return;
    }
    if inside.is_some() {
        // The cells the clauses below may read a pointer from.
        let in_arms = arms.iter().flat_map(|arm| &arm.contains);
        let clauses = definition.contains.iter().chain(in_arms);
        hold_cells_and_bind_witnesses(definition, &mut evaluation, clauses, assumptions);
    }
    let read = |arguments: &[SpecExpression]| -> Vec<_> {
        passed(arguments)
            .into_iter()
            .zip(arguments)
            .map(|(passed, argument)| {
                passed.or_else(|| {
                    inside.as_ref()?;
                    clause_argument(&evaluation, argument, assumptions)
                })
            })
            .collect()
    };
    let owned = |name, arguments| OwnedFold {
        name,
        arguments,
        arms: None,
        inside: inside.clone(),
        instance: None,
    };
    for child in &definition.children {
        crate::instrumentation::record_deterministic_work(1);
        pending.push(owned(&child.resource, read(&child.arguments)));
    }
    for child in arms.iter().flat_map(|arm| &arm.children) {
        crate::instrumentation::record_deterministic_work(1);
        pending.push(owned(&child.resource, passed(&child.arguments)));
    }
    let in_arms = arms.iter().flat_map(|arm| &arm.contains);
    for clause in definition.contains.iter().chain(in_arms) {
        crate::instrumentation::record_deterministic_work(1);
        if clause.access() != ResourceAccessMode::Own {
            continue;
        }
        let term = match clause.term() {
            ResourceTerm::Instance { resource, .. } => resource,
            term => term,
        };
        match term {
            ResourceTerm::Composite {
                name, arguments, ..
            } => pending.push(owned(name, read(arguments))),
            ResourceTerm::Token {
                name, arguments, ..
            } if name == ResourceFact::ALLOCATION_RESOURCE_NAME
                && (inside.is_some() || arguments.first().and_then(position).is_some()) =>
            {
                if let Some((pointer, bytes)) =
                    allocation_clause(&evaluation, arguments, assumptions)
                    && pointer.address() != &Address::null()
                    && !pointers_proven_equal_for_memory_resolution(
                        pointer.address(),
                        &Address::null(),
                        assumptions,
                    )
                {
                    blocks.push((pointer, bytes));
                }
            }
            _ => {}
        }
    }
}
