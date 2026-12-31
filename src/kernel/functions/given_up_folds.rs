//! The blocks a fold can own at its own arguments.
//!
//! A fold whose case is not known has no definite allocation to free, so a call
//! or loop that gives it up records the block a case would own as possibly
//! freed. The record only refuses uses of pointers into the block.

use super::*;
use crate::kernel::WrittenPointerEquality;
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

pub(super) fn composite_definition<'a>(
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
    blocks_by_case(folds, definitions, state, assumptions)
        .into_iter()
        .map(|block| (block.pointer, block.bytes))
        .collect()
}

/// A block that a fold owns in `case`.
pub(in crate::kernel) struct FoldBlock<'a> {
    pointer: Pointer,
    /// `None` if it cannot be read.
    bytes: Option<AllocationSize>,
    case: FoldCase<'a>,
}

impl FoldBlock<'_> {
    pub(in crate::kernel) fn to_owned_block(&self) -> OwnedBlock {
        (self.pointer.clone(), self.bytes.clone())
    }

    /// A block that is known to have been owned, whatever held it.
    pub(in crate::kernel) fn owned(pointer: Pointer, bytes: AllocationSize) -> Self {
        Self {
            pointer,
            bytes: Some(bytes),
            case: FoldCase::of_fold(0, "", &ResourceArguments::default()),
        }
    }
}

/// The way through the bodies of a fold to a block, and what is not known to
/// hold on it.
#[derive(Clone)]
struct FoldCase<'a> {
    /// The name and arguments of the fold.
    fold: std::rc::Rc<(String, ResourceArguments)>,
    /// Which of the folds read it is.
    number: usize,
    /// The place of each resource and arm on the way.
    path: Vec<usize>,
    /// The nearest resource on the way whose fields are known. The fields of
    /// the resources inside it are its fields and parts of its model.
    instance: Option<std::rc::Rc<ResourceInstance>>,
    /// Whether the body being read is that of `instance`.
    at_instance: bool,
    choice: FoldChoice,
    /// The conditions of the bodies on the way.
    conditions: Vec<FoldCondition<'a>>,
    /// What the bodies on the way state only in this case.
    stated: Option<std::rc::Rc<CaseFacts<'a>>>,
}

/// The facts of an arm that is one of several, of a body whose condition is not
/// known to hold, or of a resource inside a body. They hold if the fold owns a
/// block in that case, so they may name the block, and nothing else.
struct CaseFacts<'a> {
    /// Those of the bodies around it.
    around: Option<std::rc::Rc<CaseFacts<'a>>>,
    definition: &'a CompositeResourceDefinition,
    /// Where to read them, before what the body owns.
    evaluation: ExecutionState,
    contains: &'a [ResourceSpec],
    facts: &'a [SpecProposition],
    /// The names whose values the case would choose.
    bound: Vec<BindingName>,
    /// The names they give, read when a block of the case is given up.
    names: std::cell::OnceCell<BlockNamesInBodies>,
}

impl CaseFacts<'_> {
    fn names(&self, assumptions: &PureFactContext) -> &BlockNamesInBodies {
        self.names.get_or_init(|| {
            let (_, stated) = read_body(
                self.definition,
                self.evaluation.clone(),
                (self.contains, self.facts),
                &self.bound,
                assumptions,
            );
            BlockNamesInBodies::stated_by(&stated, assumptions)
        })
    }
}

/// The condition of a body on the way to a block.
#[derive(Clone)]
struct FoldCondition<'a> {
    definition: &'a CompositeResourceDefinition,
    condition: &'a SpecProposition,
    /// Those of the fold with that body.
    arguments: std::rc::Rc<[Option<ProgramValue>]>,
    /// Where to ask it again, unless it is known to hold.
    undecided: Option<std::rc::Rc<ExecutionState>>,
}

impl FoldCondition<'_> {
    /// Whether it says the same as `other`: one condition, on parameters whose
    /// arguments are proven equal.
    fn is_as_true_as(&self, other: &FoldCondition<'_>, assumptions: &PureFactContext) -> bool {
        let same_value = |name: &BindingName| {
            crate::instrumentation::record_deterministic_work(1);
            let mut parameters = self.definition.parameters.iter();
            parameters
                .position(|parameter| parameter.binding_name() == name)
                .and_then(|at| {
                    let left = self.arguments.get(at)?.as_ref()?;
                    let right = other.arguments.get(at)?.as_ref()?;
                    Some(
                        crate::kernel::memory_history::resource_field_values_proven_equal(
                            crate::kernel::ResourceFieldValue::Program(left),
                            crate::kernel::ResourceFieldValue::Program(right),
                            assumptions,
                        ),
                    )
                })
                .unwrap_or(false)
        };
        let side = |side: &SpecExpression| match side {
            SpecExpression::Value(_)
            | SpecExpression::ProgramExpression(ProgramExpression::Value(_)) => true,
            SpecExpression::ProgramExpression(ProgramExpression::Variable(name)) => {
                same_value(name)
            }
            _ => false,
        };
        std::ptr::eq(self.condition, other.condition)
            && matches!(self.condition, SpecProposition::Comparison { left, right, .. }
                if side(left) && side(right))
    }
}

#[derive(Clone, Copy, PartialEq)]
enum FoldChoice {
    Decided,
    /// The model of `instance` must be the one of this arm.
    Arm(usize),
    /// A resource inside `instance` must be in some arm.
    Inside,
}

impl<'a> FoldCase<'a> {
    fn of_fold(number: usize, name: &str, arguments: &ResourceArguments) -> Self {
        Self {
            fold: std::rc::Rc::new((name.to_owned(), arguments.clone())),
            number,
            path: Vec::new(),
            instance: None,
            at_instance: false,
            choice: FoldChoice::Decided,
            conditions: Vec::new(),
            stated: None,
        }
    }

    /// The case, where the body being read at `evaluation` also states `facts`
    /// beside `contains`.
    fn stating(
        mut self,
        definition: &'a CompositeResourceDefinition,
        (contains, facts): (&'a [ResourceSpec], &'a [SpecProposition]),
        bound: Vec<BindingName>,
        evaluation: &ExecutionState,
    ) -> Self {
        if facts.is_empty() {
            return self;
        }
        self.stated = Some(std::rc::Rc::new(CaseFacts {
            around: self.stated.take(),
            definition,
            evaluation: evaluation.clone(),
            contains,
            facts,
            bound,
            names: std::cell::OnceCell::new(),
        }));
        self
    }

    /// The other names that what is stated only in this case gives the block at
    /// `start`: one lookup for each name in each body on the way that is owned
    /// only in this case.
    fn names_of(&self, start: &Address, assumptions: &PureFactContext) -> Vec<Address> {
        let on_the_way =
            std::iter::successors(self.stated.as_deref(), |facts| facts.around.as_deref());
        let bodies: Vec<_> = on_the_way.map(|facts| facts.names(assumptions)).collect();
        // Whoever marks the block looks for what each name was before.
        BlockNamesInBodies::stated_in_any(&bodies, start)
    }

    /// The case of `instance`, at `place` in a fold with the case `self`.
    fn of_instance(&self, instance: &ResourceInstance, place: usize) -> Self {
        let mut case = self.clone();
        case.path = vec![place];
        case.instance = Some(std::rc::Rc::new(instance.clone()));
        case.at_instance = true;
        case
    }

    /// Whether the fold is known to be in this case.
    fn is_known(&self) -> bool {
        self.choice == FoldChoice::Decided
            && self
                .conditions
                .iter()
                .all(|condition| condition.undecided.is_none())
    }

    /// Whether what the body being read states is among the caller's facts: it is
    /// that of a resource with known fields, and the fold is known to be in this
    /// case. The body of a resource inside it is not opened to the caller.
    fn is_open_to_the_caller(&self) -> bool {
        self.at_instance && self.is_known()
    }

    /// The case of a resource at `place` in the body being read.
    fn inside(&self, place: usize) -> Self {
        let mut case = self.clone();
        case.path.push(place);
        case.at_instance = false;
        case
    }

    /// The case of arm `arm` of the body being read, one of several if `open`.
    fn in_arm(&self, arm: usize, open: bool) -> Self {
        let mut case = self.clone();
        case.path.push(arm);
        if open {
            case.choice = if case.at_instance {
                FoldChoice::Arm(arm)
            } else {
                FoldChoice::Inside
            };
        }
        case
    }

    /// Whether a fold with the fields of `self` is in the case that one with
    /// the fields of `other` is in, on the same way through the same bodies, and
    /// the conditions not known to hold there say the same as in `other`.
    fn is_the_case_of(
        &self,
        other: &Self,
        definitions: &[CompositeResourceDefinition],
        assumptions: &PureFactContext,
    ) -> bool {
        let conditions_hold = self.conditions.iter().all(|condition| {
            condition.undecided.is_none()
                || other
                    .conditions
                    .iter()
                    .any(|other| condition.is_as_true_as(other, assumptions))
        });
        if !conditions_hold {
            return false;
        }
        if self.choice == FoldChoice::Decided {
            return true;
        }
        let (Some(instance), Some(other_instance)) = (&self.instance, &other.instance) else {
            return false;
        };
        let equal = |index: usize| {
            crate::instrumentation::record_deterministic_work(1);
            instance
                .fields()
                .get(index)
                .zip(other_instance.fields().get(index))
                .is_some_and(|(left, right)| {
                    crate::kernel::memory_history::resource_field_values_proven_equal(
                        left,
                        right,
                        assumptions,
                    )
                })
        };
        instance.name() == other_instance.name()
            && match self.choice {
                FoldChoice::Decided => true,
                FoldChoice::Arm(_) => composite_definition(definitions, instance.name())
                    .and_then(|definition| definition.matched.as_ref())
                    .is_some_and(|matched| equal(matched.field_index)),
                FoldChoice::Inside => (0..instance.schema().fields().len()).all(equal),
            }
    }
}

/// [`blocks_of_folds`], each with the case in which its fold owns it.
pub(in crate::kernel) fn blocks_by_case<'a, 'd>(
    folds: impl IntoIterator<Item = &'a ResourceFact>,
    definitions: &'d [CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Vec<FoldBlock<'d>> {
    let mut blocks = Vec::new();
    let folds = folds.into_iter().filter(|fact| fact.is_own());
    for (number, fact) in folds.enumerate() {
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
        let mut whole = FoldCase::of_fold(number, name, written);
        if let Some(instance) = instance {
            whole = whole.of_instance(instance, 0);
        }
        let Some(definition) = composite_definition(definitions, name) else {
            continue;
        };
        let mut pending: Vec<OwnedFold<'d>> = vec![OwnedFold {
            name: definition.name(),
            arguments,
            arms,
            inside: inside.clone(),
            case: whole.clone(),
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
                        case: whole.of_instance(child, place),
                    });
                }
            }
            for (place, owned) in owned.into_iter().enumerate() {
                if let Some((pointer, bytes)) = owned.allocation_size() {
                    blocks.push(FoldBlock {
                        pointer: pointer.clone(),
                        bytes: Some(bytes),
                        case: whole.clone(),
                    });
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
                        case: whole.inside(place),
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
            case,
        }) = pending.pop()
        {
            // Two named resources may be alike in all but their case.
            let named = case.at_instance.then(|| case.path[0]);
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
                (inside, case),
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
    case: FoldCase<'a>,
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

/// The allocations of a fold that has one case and owns no other resource: all
/// the allocations it owns. `None` for any other fold.
fn allocations_of_plain_fold(
    fact: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Option<Vec<OwnedBlock>> {
    let name = match fact.resource() {
        Resource::Composite { name, .. } => name.as_str(),
        Resource::Instance(instance) => instance.name(),
        _ => return None,
    };
    let definition = composite_definition(definitions, name)?;
    if definition.matched.is_some() || definition.condition.is_some() {
        return None;
    }
    allocations_a_fold_could_own(fact, definitions, state, assumptions)
}

/// Every allocation a held fold could own, in any case `assumptions` leave
/// open, read at `state`. `None` if there may be others: it can own another
/// resource, or an allocation its arguments do not name. The work is the
/// clauses of its definition, each once.
fn allocations_a_fold_could_own(
    fact: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Option<Vec<OwnedBlock>> {
    let (name, arguments, instance) = match fact.resource() {
        Resource::Composite { name, arguments } => (name.as_str(), arguments, None),
        Resource::Instance(instance) => (instance.name(), instance.arguments(), Some(instance)),
        _ => return None,
    };
    let definition = composite_definition(definitions, name)?;
    let arms = instance
        .and_then(|instance| matched_fold(instance, definitions, assumptions))
        .map_or_else(
            || {
                let matched = definition.matched.iter();
                matched.flat_map(|matched| &matched.arms).collect()
            },
            |(_, arms)| arms,
        );
    if definition.payloads.is_some()
        || !definition.children.is_empty()
        || arms.iter().any(|arm| !arm.children.is_empty())
    {
        return None;
    }
    let values: Vec<_> = arguments
        .iter()
        .map(|argument| argument.as_program_value().cloned())
        .collect();
    let evaluation = at_arguments(definition, &values, state);
    let mut allocations = Vec::new();
    let in_arms = arms.iter().flat_map(|arm| &arm.contains);
    for clause in definition.contains.iter().chain(in_arms) {
        crate::instrumentation::record_deterministic_work(1);
        match clause.term() {
            ResourceTerm::Memory(_) => {}
            ResourceTerm::Token {
                name, arguments, ..
            } if name == ResourceFact::ALLOCATION_RESOURCE_NAME => {
                let block = allocation_clause(&evaluation, arguments, assumptions)?;
                allocations.push(block);
            }
            _ => return None,
        }
    }
    Some(allocations)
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

/// The allocations in `given_up` that are owned in every case, on their own or
/// by a fold with one case, read at `state`.
pub(in crate::kernel) fn allocations_given_up<'a>(
    given_up: impl IntoIterator<Item = &'a ResourceFact>,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Vec<OwnedBlock> {
    let owned = given_up.into_iter().filter(|fact| fact.is_own());
    owned
        .flat_map(|fact| match fact.allocation_size() {
            Some((pointer, bytes)) => vec![(pointer.clone(), Some(bytes))],
            None => {
                allocations_of_plain_fold(fact, definitions, state, assumptions).unwrap_or_default()
            }
        })
        .collect()
}

/// Adds what one fold owns at its parameters: allocations to `blocks`, and
/// resources to `pending`. With `inside`, what it owns at pointers in its own
/// cells too.
fn read_fold<'a>(
    definition: &'a CompositeResourceDefinition,
    values: Vec<Option<ProgramValue>>,
    arms: Vec<&'a ResourceMatchArm>,
    (inside, mut case): (Option<PersistentMap<&'a str, ()>>, FoldCase<'a>),
    (state, assumptions): (&ExecutionState, &PureFactContext),
    blocks: &mut Vec<FoldBlock<'a>>,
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
    // Only the body of `case.instance` itself has known fields.
    let with_fields = case
        .instance
        .as_ref()
        .filter(|instance| case.at_instance && instance.name() == definition.name())
        .and_then(|instance| instance_body_evaluation(state, instance, definition).ok());
    let mut evaluation = with_fields.unwrap_or_else(|| at_arguments(definition, &values, state));
    let unread = evaluation.clone();
    let undecided = match &definition.condition {
        None => None,
        Some(condition) => {
            let mut budget = ExecutionBudget::beside_live_state();
            match evaluate_guarded_contract_condition(
                condition,
                &evaluation,
                assumptions,
                &mut budget,
            ) {
                // A fold whose condition is known to be false owns nothing.
                Some(false) => return,
                Some(true) => None,
                None => Some(std::rc::Rc::new(evaluation.clone())),
            }
        }
    };
    if inside.is_some() {
        // The cells the clauses below may read a pointer from.
        let in_arms = arms.iter().flat_map(|arm| &arm.contains);
        let clauses = definition.contains.iter().chain(in_arms);
        hold_cells_and_bind_witnesses(definition, &mut evaluation, clauses, assumptions);
    }
    if let Some(condition) = &definition.condition {
        case.conditions.push(FoldCondition {
            definition,
            condition,
            arguments: values.as_slice().into(),
            undecided: undecided.clone(),
        });
    }
    // A parameter whose argument is not known names nothing.
    let unknown: Vec<_> = definition
        .parameters
        .iter()
        .zip(&values)
        .filter(|(_, value)| value.is_none())
        .map(|(parameter, _)| parameter.binding_name().clone())
        .collect();
    if !case.is_open_to_the_caller() {
        case = case.stating(
            definition,
            (&definition.contains, &definition.facts),
            unknown.clone(),
            &unread,
        );
    }
    let open = arms.len() > 1;
    let arms: Vec<_> = arms
        .into_iter()
        .map(|arm| {
            let mut every = definition.matched.iter().flat_map(|matched| &matched.arms);
            let place = every.position(|other| std::ptr::eq(other, arm));
            let mut case = case.in_arm(place.unwrap_or_default(), open);
            if !case.is_open_to_the_caller() {
                let bound = arm.bindings.iter().map(BindingName::from);
                let bound = bound.chain(unknown.iter().cloned()).collect();
                case = case.stating(definition, (&arm.contains, &arm.facts), bound, &unread);
            }
            (arm, case)
        })
        .collect();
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
    let owned = |name, arguments, case| OwnedFold {
        name,
        arguments,
        arms: None,
        inside: inside.clone(),
        case,
    };
    for (place, child) in definition.children.iter().enumerate() {
        crate::instrumentation::record_deterministic_work(1);
        let arguments = read(&child.arguments);
        pending.push(owned(&child.resource, arguments, case.inside(place)));
    }
    for (arm, case) in &arms {
        for (place, child) in arm.children.iter().enumerate() {
            crate::instrumentation::record_deterministic_work(1);
            let arguments = passed(&child.arguments);
            pending.push(owned(&child.resource, arguments, case.inside(place)));
        }
    }
    let own_clauses = definition.contains.iter().enumerate();
    let own_clauses = own_clauses.map(|(place, clause)| (place, clause, &case));
    let in_arms = arms.iter().flat_map(|(arm, case)| {
        let clauses = arm.contains.iter().enumerate();
        clauses.map(move |(place, clause)| (place, clause, case))
    });
    for (place, clause, case) in own_clauses.chain(in_arms) {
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
            } => pending.push(owned(name, read(arguments), case.inside(place))),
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
                    blocks.push(FoldBlock {
                        pointer,
                        bytes,
                        case: case.clone(),
                    });
                }
            }
            _ => {}
        }
    }
}

/// Whether every block a fold owns is a definite allocation at a parameter of
/// its definition, with no case to choose and no resource inside. A call that
/// takes such a fold frees those blocks, so they need no record. The work is the
/// clauses of the definition.
pub(in crate::kernel) fn owns_only_definite_blocks(
    fact: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
) -> bool {
    let name = match fact.resource() {
        Resource::Composite { name, .. } => name.as_str(),
        Resource::Instance(instance) => instance.name(),
        _ => return false,
    };
    let at_a_parameter = |definition: &CompositeResourceDefinition,
                          argument: Option<&SpecExpression>| {
        matches!(
            argument,
            Some(SpecExpression::ProgramExpression(ProgramExpression::Variable(name)))
                if definition.parameters.iter().any(|parameter| parameter.binding_name() == name)
        )
    };
    composite_definition(definitions, name).is_some_and(|definition| {
        definition.matched.is_none()
            && definition.condition.is_none()
            && definition.children.is_empty()
            && definition.contains.iter().all(|clause| {
                crate::instrumentation::record_deterministic_work(1);
                match clause.term() {
                    ResourceTerm::Memory(_) => true,
                    ResourceTerm::Token {
                        name, arguments, ..
                    } => {
                        name != ResourceFact::ALLOCATION_RESOURCE_NAME
                            || at_a_parameter(definition, arguments.first())
                    }
                    _ => false,
                }
            })
    })
}

/// The folds a call was `lent`, and those it `consumed` and `returned` at the
/// same arguments, which is as good as lent. One lookup for each fold.
pub(in crate::kernel) fn folds_given_back<'a>(
    lent: impl IntoIterator<Item = &'a ResourceFact>,
    consumed: impl IntoIterator<Item = &'a ResourceFact>,
    returned: impl IntoIterator<Item = &'a ResourceFact>,
) -> Vec<&'a ResourceFact> {
    let fold = |fact: &'a ResourceFact| match fact.resource() {
        Resource::Instance(instance) => Some((instance.name(), instance.arguments())),
        Resource::Composite { name, arguments } => Some((name.as_str(), arguments)),
        _ => None,
    };
    let returned: BTreeSet<_> = returned.into_iter().filter_map(fold).collect();
    let consumed = consumed.into_iter().filter(|fact| {
        crate::instrumentation::record_deterministic_work(1);
        fold(fact).is_some_and(|fold| returned.contains(&fold))
    });
    lent.into_iter().chain(consumed).collect()
}

/// Those of `blocks` that nothing in `held` could own. An allocation could own
/// a block it is not proven apart from, unless
/// - it was held `before` too, beside the fold that owned the block,
/// - the facts say that the two are different, as `ensures result != p` does of
///   the block or of one of a call's `arguments` at its address, or
/// - it is one of those in `taken`, which were given up beside that fold.
///
/// A fold with no resource inside it owns only allocations that its cases name.
/// Any other fold not known to own none could own any block, so the folds are
/// asked once for all blocks.
pub(in crate::kernel) fn blocks_left_unowned<'a>(
    blocks: Vec<OwnedBlock>,
    taken: Vec<OwnedBlock>,
    held: impl IntoIterator<Item = &'a ResourceFact>,
    arguments: &[ProgramValue],
    before: &ResourceContext,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Vec<(Address, Option<AllocationSize>)> {
    let may_own = |name: &str| {
        composite_definition(definitions, name)
            .is_some_and(CompositeResourceDefinition::may_own_allocation)
    };
    let arm_may_own = |arm: &&ResourceMatchArm| {
        arm.children.iter().any(|child| may_own(&child.resource))
            || arm.contains.iter().any(|clause| match clause.term() {
                ResourceTerm::Token { name, .. } => name == ResourceFact::ALLOCATION_RESOURCE_NAME,
                ResourceTerm::Memory(_) => false,
                _ => true,
            })
    };
    let mut allocations = Vec::new();
    for fact in held.into_iter().filter(|fact| fact.is_own()) {
        crate::instrumentation::record_deterministic_work(1);
        if let Some((pointer, bytes)) = fact.allocation_size() {
            if !before.contains_exact_representation(fact) {
                allocations.push((pointer.clone(), Some(bytes)));
            }
            continue;
        }
        let mut decided = std::borrow::Cow::Borrowed(assumptions);
        let could_own = match fact.resource() {
            Resource::Composite { name, .. } => may_own(name),
            Resource::Instance(instance) => {
                may_own(instance.name()) && {
                    // An `ensures` such as `result == 0` may show it empty.
                    let model = instance_arm_model_facts(instance, definitions, state, assumptions);
                    for shown in model {
                        decided =
                            std::borrow::Cow::Owned(decided.into_owned().assume_proposition(shown));
                    }
                    matched_fold(instance, definitions, &decided)
                        .is_none_or(|(_, arms)| arms.iter().any(arm_may_own))
                }
            }
            _ => false,
        };
        if could_own {
            let Some(named) = allocations_a_fold_could_own(fact, definitions, state, &decided)
            else {
                return Vec::new();
            };
            allocations.extend(named);
        }
    }
    let allocations: Vec<_> = allocations
        .into_iter()
        .map(|(pointer, size)| (pointer, size, std::cell::OnceCell::new()))
        .collect();
    let unfiled = std::cell::RefCell::new(taken);
    let taken = std::cell::OnceCell::new();
    let named = std::cell::OnceCell::new();
    blocks
        .into_iter()
        .filter(|block| {
            allocations.iter().all(|(pointer, size, was_taken)| {
                // The two lookups come first: the other questions read what is
                // known or held beside the block.
                allocations_stated_apart(&block.0, pointer, assumptions)
                    || *was_taken.get_or_init(|| {
                        taken
                            .get_or_init(|| AllocationsByAddress::new(unfiled.take(), assumptions))
                            .contain(pointer.address(), size.as_ref(), assumptions)
                    })
                    || allocations_known_apart(
                        &block.0,
                        pointer,
                        named.get_or_init(|| NamedByCall::new(arguments, assumptions)),
                        assumptions,
                    )
                    || {
                        crate::instrumentation::record_deterministic_work(1);
                        pointers_proven_distinct_for_memory_resolution(
                            block.0.address(),
                            pointer.address(),
                            assumptions,
                        )
                    }
            })
        })
        .map(|(block, bytes)| (block.address().clone(), bytes))
        .collect()
}

/// What the resource bodies with a case or a witness own and state, with those
/// of the named resources inside them.
#[derive(Default)]
struct ReadBodies {
    memory: Vec<ResourceFact>,
    facts: Vec<Proposition>,
}

/// `assumptions` with the facts that the bodies of `folds`, and of the named
/// resources inside them, state at `state`, for bodies with no case or condition
/// left to choose. They say which pointer a cell holds. A fact that names a
/// binding of the case, or a witness with no known value, is left out. A family
/// is not read again below itself. The work is the clauses of the definitions
/// read.
pub(in crate::kernel) fn with_fold_facts<'a>(
    assumptions: PureFactContext,
    folds: impl IntoIterator<Item = &'a ResourceFact>,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
) -> PureFactContext {
    read_bodies_of(assumptions, folds, definitions, state, &mut None)
}

/// [`with_fold_facts`], adding what each body read with a case or a witness owns
/// and states to `read`, if it is given.
fn read_bodies_of<'a>(
    mut assumptions: PureFactContext,
    folds: impl IntoIterator<Item = &'a ResourceFact>,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    read: &mut Option<&mut ReadBodies>,
) -> PureFactContext {
    let mut pending: Vec<_> = folds
        .into_iter()
        .filter(|fact| fact.is_own())
        .map(|fold| (fold.clone(), BTreeSet::new()))
        .collect();
    while let Some((fold, inside)) = pending.pop() {
        let mut stated = Vec::new();
        let (owned, matched) = instance_body_and_matched_children(
            &fold,
            definitions,
            state,
            &assumptions,
            Some(&mut stated),
            &mut None,
        );
        // The caller opened the folds given itself, up to the bodies read here.
        if let Some(read) = read
            && !inside.is_empty()
        {
            read.memory.extend(owned);
            read.facts.extend(stated.iter().cloned());
        }
        assumptions = stated
            .into_iter()
            .fold(assumptions, PureFactContext::assume_proposition);
        for fold in matched {
            let Resource::Instance(instance) = fold.resource() else {
                continue;
            };
            let mut inside = inside.clone();
            let Some(definition) = composite_definition(definitions, instance.name())
                .filter(|definition| inside.insert(definition.name()))
            else {
                continue;
            };
            let (contains, children, facts, bound) = if definition.matched.is_some() {
                let Ok((arm, _)) =
                    selected_instance_match_arm(instance, definition, definitions, &assumptions)
                else {
                    continue;
                };
                let bound = arm.bindings.iter().map(BindingName::from).collect();
                (&arm.contains, &arm.children, &arm.facts, bound)
            } else {
                if definition.condition.is_some()
                    && instance_body_guard_case(state, instance, definition, &assumptions)
                        != Some(true)
                {
                    continue;
                }
                (
                    &definition.contains,
                    &definition.children,
                    &definition.facts,
                    Vec::new(),
                )
            };
            let Ok(evaluation) = instance_body_evaluation(state, instance, definition) else {
                continue;
            };
            let (evaluation, stated) = read_body(
                definition,
                evaluation,
                (contains, facts),
                &bound,
                &assumptions,
            );
            if let Some(read) = read {
                read.memory
                    .extend(evaluation.resources.facts().iter().cloned());
                read.facts.extend(stated.iter().cloned());
            }
            let body = body_reading(&assumptions);
            let children = children.iter().filter_map(|child| {
                unmatched_body_child(instance, child, definitions, &evaluation, &body)
            });
            pending.extend(children.map(|child| {
                let child = ResourceFact::own(Resource::Instance(child));
                (child, inside.clone())
            }));
            assumptions = stated
                .into_iter()
                .fold(assumptions, PureFactContext::assume_proposition);
        }
    }
    assumptions
}

/// `assumptions` to read the body of a held resource with: what its clauses need
/// was shown when it was folded.
fn body_reading(assumptions: &PureFactContext) -> PureFactContext {
    assumptions
        .clone()
        .allow_symbolic_contract_loads()
        .prefer_symbolic_external_loads()
        .assume_entry_clause_spans()
        .assume_held_resource_domains()
}

/// The body of `definition` that owns `contains` and states `facts`, read at
/// `evaluation`: the same with its memory held and its witnesses bound, and the
/// comparisons among its facts that name none of `bound` or a witness with no
/// known value.
fn read_body(
    definition: &CompositeResourceDefinition,
    mut evaluation: ExecutionState,
    (contains, facts): (&[ResourceSpec], &[SpecProposition]),
    bound: &[BindingName],
    assumptions: &PureFactContext,
) -> (ExecutionState, Vec<Proposition>) {
    let assumptions = body_reading(assumptions);
    evaluation.resources = ResourceContext::new_with_equalities(&assumptions);
    hold_cells_and_bind_witnesses(definition, &mut evaluation, contains.iter(), &assumptions);
    let witnesses = definition
        .witnesses
        .iter()
        .map(ProgramParameter::binding_name);
    let unknown = witnesses.filter(|witness| evaluation.locals.get(witness).is_none());
    let bound: Vec<_> = bound.iter().chain(unknown).cloned().collect();
    let facts = facts.iter().filter(|fact| {
        matches!(fact, SpecProposition::Comparison { left, right, .. }
            if names_none_of(left, &bound) && names_none_of(right, &bound))
    });
    let stated = lowered_body_facts(&evaluation, contains, facts.collect(), &assumptions).collect();
    (evaluation, stated)
}

/// Whether `side` of a fact is a value, a field, a C expression, or a cell, an
/// address, a cast or a sum of these, that names none of `bound`. No field shares
/// a name with one.
fn names_none_of(side: &SpecExpression, bound: &[BindingName]) -> bool {
    match side {
        SpecExpression::Value(_) | SpecExpression::ResourceField { .. } => true,
        SpecExpression::ProgramExpression(expression) => !bound
            .iter()
            .any(|name| program_expression_mentions_variable(expression, name)),
        SpecExpression::MemoryLoad { pointer, .. }
        | SpecExpression::Subobject { pointer, .. }
        | SpecExpression::PointerCoercion(pointer, _)
        | SpecExpression::Cast(pointer, _) => names_none_of(pointer, bound),
        SpecExpression::ObjectAddress(address) => names_none_of(&address.base, bound),
        SpecExpression::PointerOffset {
            pointer: left,
            elements: right,
            ..
        }
        | SpecExpression::Add(left, right)
        | SpecExpression::Subtract(left, right) => {
            names_none_of(left, bound) && names_none_of(right, bound)
        }
        _ => false,
    }
}

/// The starts of the blocks `held` owns, by an allocation or a fold.
pub(in crate::kernel) fn blocks_held<'a>(
    held: impl IntoIterator<Item = &'a ResourceFact>,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Vec<Address> {
    let (tokens, folds): (Vec<_>, Vec<_>) = held
        .into_iter()
        .filter(|fact| fact.is_own())
        .partition(|fact| fact.allocation_size().is_some());
    let in_folds = blocks_of_folds(folds, definitions, state, assumptions);
    let tokens = tokens.iter().filter_map(|fact| fact.allocation_size());
    in_folds
        .into_iter()
        .map(|(block, _)| block.address().clone())
        .chain(tokens.map(|(pointer, _)| pointer.address().clone()))
        .collect()
}

/// `lost`, some of `blocks`, each also under the names that are stated only in
/// the case in which it was owned. One lookup for each block.
pub(in crate::kernel) fn with_names_in_case(
    lost: Vec<(Address, Option<AllocationSize>)>,
    blocks: &[FoldBlock<'_>],
    assumptions: &PureFactContext,
) -> Vec<(Address, Option<AllocationSize>)> {
    let starts: BTreeMap<_, _> = lost.iter().cloned().collect();
    let mut named = Vec::new();
    for block in blocks {
        crate::instrumentation::record_deterministic_work(1);
        let start = block.pointer.address();
        if let Some(bytes) = starts.get(start) {
            let names = block.case.names_of(start, assumptions).into_iter();
            named.extend(names.map(|name| (name, bytes.clone())));
        }
    }
    named.extend(lost);
    named
}

/// Those of `blocks` that nothing in `returned` may hold. A resource may hold a
/// block that one of the clauses left to it owns, or one that it names, if it
/// can own what no clause at its arguments tells. The work is the clauses of
/// what is returned, and one lookup for each block.
pub(in crate::kernel) fn blocks_no_owner_may_hide<'a, 'd>(
    blocks: Vec<(Pointer, AllocationSize)>,
    returned: impl Iterator<Item = &'a ResourceFact> + Clone,
    definitions: &'d [CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Vec<FoldBlock<'d>> {
    if blocks.is_empty() {
        return Vec::new();
    }
    let owned = AllocationsByAddress::new(
        blocks_of_folds(returned.clone(), definitions, state, assumptions),
        assumptions,
    );
    let mut named = BTreeSet::new();
    for fact in returned.filter(|fact| fact.is_own()) {
        crate::instrumentation::record_deterministic_work(1);
        let (arguments, may_hide) = match fact.resource() {
            Resource::Token { name, arguments } => (arguments, token_may_hold_memory(name)),
            Resource::Composite { name, arguments } => (
                arguments,
                may_own_untold(fact, name, definitions, state, assumptions),
            ),
            Resource::Instance(instance) => (
                instance.arguments(),
                may_own_untold(fact, instance.name(), definitions, state, assumptions),
            ),
            _ => continue,
        };
        if may_hide {
            let pointers = (0..arguments.len()).filter_map(|index| arguments.pointer(index));
            named.extend(pointers.map(|pointer| pointer.address().clone()));
        }
    }
    blocks
        .into_iter()
        .filter(|(pointer, bytes)| {
            !named.contains(pointer.address())
                && !owned.contain(pointer.address(), Some(bytes), assumptions)
        })
        .map(|(pointer, bytes)| FoldBlock::owned(pointer, bytes))
        .collect()
}

/// Whether the resource `fact`, of the family `name`, can own a block that none
/// of its allocation clauses, read at its arguments, owns.
fn may_own_untold(
    fact: &ResourceFact,
    name: &str,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> bool {
    composite_definition(definitions, name)
        .is_none_or(CompositeResourceDefinition::may_hide_a_block)
        && allocations_a_fold_could_own(fact, definitions, state, assumptions).is_none()
}

/// Those of `blocks` that `held` does not show to be owned still: no allocation
/// and no fold owns a block at a pointer the path proves equal. A fold whose
/// case is not known owns it if
/// - it does so in every case left when the pointer is not null, or
/// - its case is the one in which the block was owned before, as
///   `ensures h.m == old(h.m)` says.
///
/// A block it does not show is returned also under the names stated only in its
/// case. One lookup for each block, each clause of the folds read and each such
/// name, and the cases of each block's fold again if none is known.
pub(in crate::kernel) fn blocks_not_shown_held<'a>(
    blocks: Vec<FoldBlock<'_>>,
    held: impl IntoIterator<Item = &'a ResourceFact>,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    loop_step: Option<&KeptByLoop>,
    assumptions: &PureFactContext,
) -> Vec<(Address, Option<AllocationSize>)> {
    let (tokens, folds): (Vec<_>, Vec<_>) = held
        .into_iter()
        .filter(|fact| fact.is_own())
        .partition(|fact| fact.allocation_size().is_some());
    let in_folds = blocks_by_case(folds, definitions, state, assumptions);
    // Pointers read from one cell with no write to it in between are equal.
    let mut known = assumptions.clone();
    let pointers = blocks.iter().chain(&in_folds).map(|block| &block.pointer);
    let of_tokens = tokens.iter().filter_map(|fact| fact.allocation_size());
    for pointer in pointers.chain(of_tokens.map(|(pointer, _)| pointer)) {
        let read = pointer.address();
        if let Some(there) = where_last_changed(read, loop_step).filter(|there| there != read) {
            let same =
                crate::kernel::eval::operators::pointer_equality_condition(read.clone(), there);
            known = known.assume_proposition(Proposition::condition_is(same, true));
        }
    }
    let assumptions = &known;
    // Registering an address may join classes, so every class is read after.
    let graph = &assumptions.equality_graph;
    let register = |pointer: &Address| {
        crate::instrumentation::record_deterministic_work(1);
        graph.register_address(pointer)
    };
    let tokens = tokens.iter().filter_map(|fact| fact.allocation_size());
    let tokens = tokens.map(|(pointer, _)| register(pointer.address()));
    let starts: Vec<_> = in_folds
        .into_iter()
        .map(|block| (block.pointer.address().clone(), block.case))
        .collect();
    let in_folds = starts
        .iter()
        .map(|(start, case)| (register(start), case.clone()));
    let tokens: Vec<_> = tokens.collect();
    let in_folds: Vec<_> = in_folds.collect();
    let asked: Vec<_> = blocks
        .into_iter()
        .map(|block| (register(block.pointer.address()), block))
        .collect();
    let mut owned = BTreeMap::<_, OwnersAtAddress<'_>>::new();
    for address in &tokens {
        let owners = owned.entry(graph.address_class(*address)).or_default();
        owners.known = true;
    }
    for (address, case) in &in_folds {
        let owners = owned.entry(graph.address_class(*address)).or_default();
        owners.known |= case.is_known();
        owners.cases.push(case.clone());
    }
    let mut unshown = Vec::new();
    for (address, block) in asked {
        let still_owned = owned
            .get_mut(&graph.address_class(address))
            .is_some_and(|owners| {
                let start = block.pointer.address();
                owners.own(start, &block, definitions, state, assumptions)
            });
        if !still_owned {
            let names = block.case.names_of(block.pointer.address(), assumptions);
            unshown.push((address, block, names));
        }
    }
    if unshown.is_empty() {
        return Vec::new();
    }
    // What a body states only in one case may name the block on either side, as
    // `fact o->p == q` does where `ensures h.q == old(h.q)` keeps the field.
    let mut named = Vec::new();
    for (start, case) in &starts {
        let names = case.names_of(start, assumptions).into_iter();
        named.extend(names.map(|name| (register(&name), case.clone())));
    }
    let asked: Vec<_> = unshown
        .into_iter()
        .map(|(address, block, names)| {
            let mut at = vec![(address, block.pointer.address().clone())];
            at.extend(names.into_iter().map(|name| (register(&name), name)));
            (at, block)
        })
        .collect();
    let mut owned = BTreeMap::<_, OwnersAtAddress<'_>>::new();
    for address in tokens {
        let owners = owned.entry(graph.address_class(address)).or_default();
        owners.known = true;
    }
    for (address, case) in in_folds.into_iter().chain(named) {
        let owners = owned.entry(graph.address_class(address)).or_default();
        owners.known |= case.is_known();
        owners.cases.push(case);
    }
    let mut lost = Vec::new();
    for (at, block) in asked {
        let still_owned = at.iter().any(|(address, start)| {
            owned
                .get_mut(&graph.address_class(*address))
                .is_some_and(|owners| owners.own(start, &block, definitions, state, assumptions))
        });
        if !still_owned {
            lost.extend(at.into_iter().map(|(_, name)| (name, block.bytes.clone())));
        }
    }
    lost
}

/// `pointer`, if it was read from a cell, as read where that cell last changed:
/// two reads with no write to the cell between them then have one name. A cell
/// that `loop_step` kept is looked up again where the loop was entered. Each is
/// one index lookup, and one for each call since that the cell was kept from.
fn where_last_changed(pointer: &Address, loop_step: Option<&KeptByLoop>) -> Option<Address> {
    let read = pointer.as_loaded_value()?;
    let cell = &read.defining_address;
    let width = crate::kernel::C_POINTER_BYTE_WIDTH;
    let mut since = read.point.unchanged_since(cell, width)?;
    if let Some(kept) = loop_step
        && kept.top.id().is_some()
        && kept.top.id() == since.id()
        && !crate::kernel::primitives::block_is_never_address_taken_local(&cell.base)
        && kept.ranges.holds_cell(cell, width)
    {
        since = kept.entry.unchanged_since(cell, width)?;
    }
    let mut there = Address::loaded_value_at(&since, cell);
    there.set_offset(read.displacement);
    Some(there)
}

/// What the step from a loop's entry to its head shows no pass can write.
pub(in crate::kernel) struct KeptByLoop {
    entry: ProgramPoint,
    top: ProgramPoint,
    ranges: CallKeptRanges,
}

impl KeptByLoop {
    /// Reads the steps from `entry` to `top` once. `None` if one of them is not
    /// the loop's own and may write a cell, or the loop's recorded no range.
    pub(in crate::kernel) fn between(entry: &ExecutionState, top: &ExecutionState) -> Option<Self> {
        let mut ranges = None;
        let only_loop = top
            .memory_point()
            .visit_steps_since(&entry.memory_point(), |step| match step {
                MemoryDerivation::LoopHavoc {
                    kept_by_function, ..
                } if ranges.is_none() => {
                    ranges.clone_from(kept_by_function);
                    ranges.is_some()
                }
                MemoryDerivation::BlockDeclared { .. }
                | MemoryDerivation::CellObserved { .. }
                | MemoryDerivation::CellsForgotten { .. }
                | MemoryDerivation::ContractAllocationClaimsChanged { .. } => true,
                // No cell a pointer names is in such a local.
                MemoryDerivation::Store { pointer, .. } => {
                    crate::kernel::primitives::block_is_never_address_taken_local(&pointer.base)
                }
                _ => false,
            });
        Some(Self {
            entry: entry.program_point(),
            top: top.program_point(),
            ranges: ranges.filter(|_| only_loop == Some(true))?,
        })
    }
}

/// The name and arguments of a fold, and the way through its bodies.
type WayToBlock = (std::rc::Rc<(String, ResourceArguments)>, Vec<usize>);

/// What owns the blocks at one address.
#[derive(Default)]
struct OwnersAtAddress<'a> {
    /// Whether an allocation, or a fold in every case left to it, does.
    known: bool,
    /// The cases in which a fold does, until they are asked for.
    cases: Vec<FoldCase<'a>>,
    /// The same after they were asked for, by the way to the block.
    left: Option<BTreeMap<WayToBlock, Vec<FoldCase<'a>>>>,
}

impl<'a> OwnersAtAddress<'a> {
    /// Whether `block`, known by this address as `start`, is shown to be owned at `state`.
    fn own(
        &mut self,
        start: &Address,
        block: &FoldBlock<'_>,
        definitions: &[CompositeResourceDefinition],
        state: &ExecutionState,
        assumptions: &PureFactContext,
    ) -> bool {
        if self.known {
            return true;
        }
        if self.left.is_none() {
            // A block that is owned is not at null.
            let null = crate::kernel::eval::operators::pointer_is_null_condition(start.clone());
            let stated = assumptions;
            let assumptions = assumptions
                .clone()
                .assume_proposition(Proposition::condition_is(null, false));
            self.settle((start, stated), definitions, state, &assumptions);
        }
        let way = (block.case.fold.clone(), block.case.path.clone());
        self.known
            || self
                .left
                .as_ref()
                .and_then(|left| left.get(&way))
                .is_some_and(|cases| {
                    cases
                        .iter()
                        .any(|case| case.is_the_case_of(&block.case, definitions, assumptions))
                })
    }

    /// Reads the cases under `assumptions`: which are left, and whether a fold
    /// owns the block in each case left to it. An arm whose facts put `start` at
    /// null beside `stated`, what is known without the block, is not left.
    fn settle(
        &mut self,
        (start, stated): (&Address, &PureFactContext),
        definitions: &[CompositeResourceDefinition],
        state: &ExecutionState,
        assumptions: &PureFactContext,
    ) {
        let mut left = BTreeMap::<_, Vec<_>>::new();
        // The arms of one resource that own the block.
        let mut arms = BTreeMap::<_, (std::rc::Rc<ResourceInstance>, BTreeSet<usize>)>::new();
        for mut case in std::mem::take(&mut self.cases) {
            crate::instrumentation::record_deterministic_work(1);
            for condition in &mut case.conditions {
                crate::instrumentation::record_deterministic_work(1);
                let mut budget = ExecutionBudget::beside_live_state();
                if condition.undecided.as_ref().is_some_and(|evaluation| {
                    evaluate_guarded_contract_condition(
                        condition.condition,
                        evaluation,
                        assumptions,
                        &mut budget,
                    ) == Some(true)
                }) {
                    condition.undecided = None;
                }
            }
            if case.is_known() {
                self.known = true;
                return;
            }
            if case
                .conditions
                .iter()
                .all(|condition| condition.undecided.is_none())
                && let (FoldChoice::Arm(arm), Some(instance)) = (case.choice, &case.instance)
            {
                let (_, owning) = arms
                    .entry((case.number, case.path[0]))
                    .or_insert_with(|| (instance.clone(), BTreeSet::new()));
                owning.insert(arm);
            }
            let way = (case.fold.clone(), case.path.clone());
            left.entry(way).or_default().push(case);
        }
        self.known = arms.into_values().any(|(instance, owning)| {
            let decided = instance_arm_model_facts(&instance, definitions, state, assumptions)
                .into_iter()
                .fold(assumptions.clone(), PureFactContext::assume_proposition);
            matched_fold(&instance, definitions, &decided).is_some_and(|(definition, left)| {
                let every = definition.matched.iter().flat_map(|matched| &matched.arms);
                every
                    .enumerate()
                    .filter(|(_, arm)| left.iter().any(|left| std::ptr::eq(*left, *arm)))
                    .all(|(place, arm)| {
                        owning.contains(&place)
                            || arm_puts_at_null(arm, start, (&instance, definition), state, stated)
                    })
            })
        });
        self.left = Some(left);
    }
}

/// Whether the facts of `arm`, one of the body of `instance`, say beside
/// `assumptions` that `start` is null. The work is the clauses of the arm.
fn arm_puts_at_null(
    arm: &ResourceMatchArm,
    start: &Address,
    (instance, definition): (&ResourceInstance, &CompositeResourceDefinition),
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> bool {
    let Ok(evaluation) = instance_body_evaluation(state, instance, definition) else {
        return false;
    };
    let bound: Vec<_> = arm.bindings.iter().map(BindingName::from).collect();
    let (_, stated) = read_body(
        definition,
        evaluation,
        (&arm.contains, &arm.facts),
        &bound,
        assumptions,
    );
    let stated = stated
        .into_iter()
        .fold(assumptions.clone(), PureFactContext::assume_proposition);
    pointers_proven_equal_for_memory_resolution(start, &Address::null(), &stated)
}

/// The blocks that `released` could own at `before` and that other threads may
/// have freed once it is in its mutex. `again` is the resource as the next lock
/// may hand it out, read at `after`. The work is that of a call lent `released`.
pub(in crate::kernel) fn blocks_others_may_free(
    (released, before): (&ResourceFact, &ExecutionState),
    (again, after): (&ResourceFact, &ExecutionState),
    definitions: &[CompositeResourceDefinition],
    assumptions: &PureFactContext,
) -> Vec<(Address, Option<AllocationSize>)> {
    crate::instrumentation::measure_operation(
        "pthread_mutex_unlock",
        "mutex transition",
        "unlock released blocks",
        || {
            let blocks = blocks_by_case([released], definitions, before, assumptions);
            if blocks.is_empty() {
                return Vec::new();
            }
            let known = with_fold_facts(assumptions.clone(), [released], definitions, before);
            let known = with_fold_facts(known, [again], definitions, after);
            let unshown = blocks_not_shown_held(blocks, [again], definitions, after, None, &known);
            with_other_names(
                at_equal_fields(unshown, [released], &known),
                || {
                    let given = std::iter::once(released);
                    held_with_given(before.resources(), given, definitions, before, assumptions)
                },
                Some(after.resources()),
                &known,
            )
        },
    )
}

/// `lost` with each block also at the pointer fields of `folds` that
/// `assumptions` prove equal to its pointer. A path may know a pointer only by
/// such a field, as after `ensures result == h.q`, while the body's `fact
/// o->p == q` ties the field to the cell. One lookup for each block and field.
pub(in crate::kernel) fn at_equal_fields<'a>(
    mut lost: Vec<(Address, Option<AllocationSize>)>,
    folds: impl IntoIterator<Item = &'a ResourceFact>,
    assumptions: &PureFactContext,
) -> Vec<(Address, Option<AllocationSize>)> {
    if lost.is_empty() {
        return lost;
    }
    let graph = &assumptions.equality_graph;
    let register = |pointer: &Address| {
        crate::instrumentation::record_deterministic_work(1);
        graph.register_address(pointer)
    };
    let mut fields = Vec::new();
    for fact in folds {
        if let Resource::Instance(instance) = fact.resource() {
            for (value, _) in instance
                .fields()
                .iter()
                .zip(instance.schema().fields().iter())
            {
                if let crate::kernel::ResourceFieldValue::Program(ProgramValue::Pointer(pointer)) =
                    value
                {
                    fields.push((register(pointer.address()), pointer.address().clone()));
                }
            }
        }
    }
    let blocks: Vec<_> = lost
        .iter()
        .map(|(pointer, bytes)| (register(pointer), bytes.clone()))
        .collect();
    // Registering an address may join classes, so every class is read after.
    let blocks: BTreeMap<_, _> = blocks
        .into_iter()
        .map(|(address, bytes)| (graph.address_class(address), bytes))
        .collect();
    lost.extend(fields.into_iter().filter_map(|(address, field)| {
        let bytes = blocks.get(&graph.address_class(address))?;
        Some((field, bytes.clone()))
    }));
    lost
}

/// Restates the `contains` and `separate` facts added to `earlier` that describe
/// a resource in `before` as facts about `after`, the same state with the blocks
/// that may have been freed marked in it. A mark writes no byte, so a resource
/// covers what it did. Only `after` is a state that a proof can name. The work
/// is the facts added, and none if nothing was marked.
pub(in crate::kernel) fn describe_after_marks(
    facts: &mut ExecutionFacts,
    earlier: &ExecutionFacts,
    before: &ExecutionState,
    after: &ExecutionState,
) {
    let (before, after) = (
        crate::kernel::primitives::ResourceMoment::current(before),
        crate::kernel::primitives::ResourceMoment::current(after),
    );
    if before.memory == after.memory {
        return;
    }
    let Some(added) = facts.appended_since(earlier) else {
        return;
    };
    let mut restated = earlier.clone();
    for fact in added.iter() {
        crate::instrumentation::record_deterministic_work(1);
        let mut fact = fact.clone();
        if let Some(described) = described_after(&fact.proposition, &before, &after) {
            fact.proposition = std::sync::Arc::new(described);
        }
        restated.push(fact);
    }
    *facts = restated;
}

/// The pointers that `facts` say `result` is, or may be, as `result == q or
/// result == 0` does, each beside `result`. One look at each part of a fact.
pub(in crate::kernel) fn equal_to_result(
    result: &Address,
    facts: &ExecutionFacts,
) -> Vec<(Address, Address)> {
    let mut equal = Vec::new();
    let mut parts: Vec<_> = facts.fact_iter().map(|fact| fact.proposition()).collect();
    while let Some(part) = parts.pop() {
        crate::instrumentation::record_deterministic_work(1);
        let condition = match part {
            Proposition::ConditionIs(condition, true) => condition,
            Proposition::And(left, right) | Proposition::Or(left, right) => {
                parts.extend([&**left, &**right]);
                continue;
            }
            Proposition::Implies(_, then) => {
                parts.push(then);
                continue;
            }
            _ => continue,
        };
        let pair = condition.with_written_pointer_equality(|pair| match pair {
            WrittenPointerEquality::Address(pair) => Some(pair.map(Address::clone)),
            WrittenPointerEquality::Pointer(pair) => {
                Some(pair.map(|pointer| pointer.address().clone()))
            }
            WrittenPointerEquality::Offset(_) => None,
        });
        match pair.flatten() {
            Some([left, right]) if left == *result => equal.push((left, right)),
            Some([left, right]) if right == *result => equal.push((right, left)),
            _ => {}
        }
    }
    equal
}

/// `proposition` with every resource it describes at `before` described at
/// `after`, or `None` if there is none.
fn described_after(
    proposition: &Proposition,
    before: &crate::kernel::primitives::ResourceMoment,
    after: &crate::kernel::primitives::ResourceMoment,
) -> Option<Proposition> {
    fn resource_after(
        resource: &Resource,
        before: &crate::kernel::primitives::ResourceMoment,
        after: &crate::kernel::primitives::ResourceMoment,
    ) -> Option<Resource> {
        if let Resource::Star(pair) = resource {
            let (left, right) = (
                resource_after(&pair.0, before, after),
                resource_after(&pair.1, before, after),
            );
            return (left.is_some() || right.is_some()).then(|| {
                Resource::star(
                    left.unwrap_or_else(|| pair.0.clone()),
                    right.unwrap_or_else(|| pair.1.clone()),
                )
            });
        }
        let moment = resource.moment()?;
        (moment.memory == before.memory).then(|| {
            let mut described = after.clone();
            described.while_held = moment.while_held;
            resource.with_moment(Some(described))
        })
    }
    let pair = |left: &Resource, right: &Resource| {
        let (new_left, new_right) = (
            resource_after(left, before, after),
            resource_after(right, before, after),
        );
        (new_left.is_some() || new_right.is_some()).then(|| {
            (
                Box::new(new_left.unwrap_or_else(|| left.clone())),
                Box::new(new_right.unwrap_or_else(|| right.clone())),
            )
        })
    };
    match proposition {
        Proposition::ResourceContains { parent, child } => {
            let (parent, child) = pair(parent, child)?;
            Some(Proposition::ResourceContains { parent, child })
        }
        Proposition::ResourceSeparate { left, right } => {
            let (left, right) = pair(left, right)?;
            Some(Proposition::ResourceSeparate { left, right })
        }
        Proposition::And(left, right) => {
            let (new_left, new_right) = (
                described_after(left, before, after),
                described_after(right, before, after),
            );
            (new_left.is_some() || new_right.is_some()).then(|| {
                Proposition::And(
                    new_left.map_or_else(|| left.clone(), Box::new),
                    new_right.map_or_else(|| right.clone(), Box::new),
                )
            })
        }
        Proposition::Exists {
            name,
            var,
            sort,
            body,
        } => Some(Proposition::Exists {
            name: name.clone(),
            var: *var,
            sort: sort.clone(),
            body: Box::new(described_after(body, before, after)?),
        }),
        _ => None,
    }
}

/// `blocks`, each also under its other names: those that the facts of the
/// resources given up state, and those its start had before the last calls,
/// stores and loops that kept the cell it was read from. A pointer known by
/// either is to the same block. `opened` is what the function held when it gave
/// the blocks up, asked for once. An address is left out where `kept`, which the
/// function owned all along beside what it gave up, owns it. The walk back is of
/// a fixed length for each block, and the rest is one lookup for each name.
pub(in crate::kernel) fn with_other_names(
    blocks: Vec<(Address, Option<AllocationSize>)>,
    opened: impl FnOnce() -> HeldWithGiven,
    kept: Option<&ResourceContext>,
    assumptions: &PureFactContext,
) -> Vec<(Address, Option<AllocationSize>)> {
    if blocks.is_empty() {
        return blocks;
    }
    crate::instrumentation::measure_operation(
        "kernel",
        "given up blocks",
        "other names of given up blocks",
        || {
            let opened = opened();
            let stated = BlockNamesInBodies::stated_by(&opened.facts, assumptions);
            let mut named = Vec::with_capacity(blocks.len());
            for (start, size) in blocks {
                let mut names = stated.of(&start, || &opened.memory, assumptions);
                names.push(start);
                names.retain(|name| {
                    kept.and_then(|kept| {
                        kept.owned_memory_member_covering_access(name, 1, assumptions)
                    })
                    .is_none()
                });
                named.extend(names.into_iter().map(|name| (name, size.clone())));
            }
            named
        },
    )
}

/// What a function held where it gave up some resources, with those opened.
pub(in crate::kernel) struct HeldWithGiven {
    memory: ResourceContext,
    /// What the bodies opened state.
    facts: Vec<Proposition>,
}

/// The memory of `kept` and of `given`, opened: what a function held at `state`,
/// where it gave up `given`. The cell that names a block is mostly inside the
/// fold that owns it, and a store left that cell alone only beside both.
pub(in crate::kernel) fn held_with_given<'a>(
    kept: &ResourceContext,
    given: impl Iterator<Item = &'a ResourceFact>,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> HeldWithGiven {
    let mut facts = Vec::new();
    let given: Vec<_> = given.collect();
    // A body with a case or a witness is not opened below.
    let mut read = ReadBodies::default();
    read_bodies_of(
        assumptions.clone(),
        given.iter().copied(),
        definitions,
        state,
        &mut Some(&mut read),
    );
    let given = given.into_iter();
    let given =
        ResourceContext::new_with_equalities(assumptions).unchecked_with_facts(given.cloned());
    let (opened, _) = with_instances_opened(
        &given,
        definitions,
        CompositeResourceDefinition::may_own_allocation,
        || state.clone(),
        assumptions,
        Some(&mut facts),
    );
    let opened =
        expand_composites_for_frame(&opened, definitions, &state.program_point(), assumptions)
            .unwrap_or(opened);
    let memory = kept
        .clone()
        .unchecked_with_facts(opened.memory_input_facts().keys().cloned())
        .unchecked_with_facts(read.memory);
    facts.extend(read.facts);
    HeldWithGiven { memory, facts }
}

impl ExecutionState {
    /// Records that `blocks` may have been freed on the way to this state.
    pub(in crate::kernel) fn note_possibly_freed(
        &mut self,
        blocks: Vec<(Address, Option<AllocationSize>)>,
    ) {
        if blocks.is_empty() {
            return;
        }
        // A block that is marked already does not show that it was freed again.
        let marked = |(block, _): &(Address, _)| self.memory().is_marked_freed(block);
        if !self.joined_paths.is_empty() && blocks.iter().any(marked) {
            self.joined_paths = Default::default();
        }
        let memory = blocks
            .into_iter()
            .fold(self.memory().clone(), |memory, block| {
                memory.with_possibly_freed_allocation(block)
            });
        self.stage_memory(memory);
        self.complete_staged_memory();
    }
}
