//! What the calls in a loop's body free, by their contracts.
//!
//! The answer decides only which of two refusals applies to a pointer a pass
//! leaves freed. A pass's end checks what the pass really left.

use super::freed_cells::{POINTER, constant_offset};
use super::*;
use std::sync::Arc;

/// What the contracts of the functions a loop calls say about their pointer
/// arguments.
pub(super) struct CallsThatFree<'a> {
    environment: Option<&'a ExecutionEnvironment>,
    /// What each function asked about frees.
    freed: std::cell::RefCell<BTreeMap<*const FunctionContractInterface, Arc<[GivenBlock]>>>,
    /// The pointer cells each may write.
    stored: std::cell::RefCell<BTreeMap<*const FunctionContractInterface, Arc<StoredCells>>>,
}

/// The pointer cells a contract lets a function write, by the argument that
/// reaches each.
pub(super) struct StoredCells {
    /// The argument and the place in the object it points to.
    pub(super) named: Vec<(usize, i64)>,
    /// The arguments through which it may write cells with no such place, as
    /// `a[k]` has none, and whether it may write any without an argument.
    pub(super) unnamed: Vec<Option<usize>>,
    /// Which of its parameters are pointers.
    pub(super) pointers: Vec<usize>,
}

/// The locals a call may read or write through the pointers it is given.
pub(super) enum Reached<'a> {
    /// Those whose addresses are arguments.
    Only(Vec<&'a BindingName>),
    /// Any whose address is taken.
    Any,
}

impl<'a> CallsThatFree<'a> {
    pub(super) fn new(environment: Option<&'a ExecutionEnvironment>) -> Self {
        Self {
            environment,
            freed: Default::default(),
            stored: Default::default(),
        }
    }

    /// The pointer cells a call of `callee` may write.
    pub(super) fn stored(&self, callee: &'a FunctionContractInterface) -> Arc<StoredCells> {
        let mut stored = self.stored.borrow_mut();
        let stored = stored
            .entry(std::ptr::from_ref(callee))
            .or_insert_with(|| cells_stored_by(callee).into());
        stored.clone()
    }

    /// The blocks a call of `callee` consumes for good, sorted.
    pub(super) fn blocks(&self, callee: &'a FunctionContractInterface) -> Arc<[GivenBlock]> {
        let mut freed = self.freed.borrow_mut();
        let freed = freed.entry(std::ptr::from_ref(callee)).or_insert_with(|| {
            let mut blocks = blocks_freed_by(callee);
            blocks.sort();
            blocks.dedup();
            blocks.into()
        });
        freed.clone()
    }

    /// The contracts a call answers to, found as the call itself finds them.
    /// The name of a call through a pointer only describes it.
    pub(super) fn interfaces(
        &self,
        function_name: &str,
        dispatch: crate::kernel::CallDispatch,
        callee: Option<&crate::kernel::Callee>,
        state: &ExecutionState,
        assumptions: &PureFactContext,
        budget: &mut ExecutionBudget,
    ) -> Vec<&'a FunctionContractInterface> {
        let Some(environment) = self.environment else {
            return Vec::new();
        };
        let direct = |name: &str| {
            let function = environment.callee_declaration(name);
            Vec::from_iter(function.map(ProgramFunction::contract_interface))
        };
        let Some(callee) = callee else {
            return match dispatch {
                crate::kernel::CallDispatch::Direct => direct(function_name),
                crate::kernel::CallDispatch::CppVirtual => {
                    let function = environment.virtual_callee(function_name);
                    Vec::from_iter(function.map(ProgramFunction::contract_interface))
                }
            };
        };
        let pointer = evaluate_loop_effect_segment_pointer(
            state,
            &callee.pointer,
            assumptions,
            "called pointer",
            budget,
        );
        let Ok(Some(pointer)) = pointer else {
            return Vec::new();
        };
        if let AddressBase::Function(name) = &pointer.address().base {
            return direct(name);
        }
        assumptions
            .function_contract_facts_for(pointer.address())
            .filter_map(|(name, _)| environment.get_function_contract(&name))
            .map(|contract| contract.interface())
            .collect()
    }

    /// The locals the call passes by name whose blocks it consumes, and what
    /// it may read or write through its other arguments.
    pub(super) fn arguments<'s>(
        &self,
        function_name: &str,
        arguments: &'s [ProgramExpression],
    ) -> (Vec<&'s BindingName>, Reached<'s>) {
        let function = self
            .environment
            .and_then(|known| known.get_function(function_name));
        let blocks = function.map(|function| self.blocks(function.contract_interface()));
        let mut freed = Vec::new();
        let mut reached = Reached::Only(Vec::new());
        for (index, argument) in arguments.iter().enumerate() {
            let name = variable_under_casts(argument);
            let consumed = GivenBlock::Argument(index);
            if blocks
                .as_ref()
                .is_some_and(|blocks| blocks.binary_search(&consumed).is_ok())
            {
                freed.extend(name);
                continue;
            }
            let parameter = function.and_then(|function| function.parameters().get(index));
            if parameter.is_some_and(|parameter| !parameter.program_type().is_pointer()) {
                continue;
            }
            let mut inner = argument;
            while let ProgramExpression::Cast { expression, .. } = inner {
                inner = expression;
            }
            match (inner, &mut reached) {
                (ProgramExpression::AddressOf(place), Reached::Only(names))
                    if matches!(&**place, ProgramExpression::Variable(_)) =>
                {
                    names.extend(variable_under_casts(place));
                }
                (ProgramExpression::Value(_) | ProgramExpression::StringLiteral(_), _) => {}
                _ => reached = Reached::Any,
            }
        }
        (freed, reached)
    }
}

pub(super) fn variable_under_casts(mut expression: &ProgramExpression) -> Option<&BindingName> {
    while let ProgramExpression::Cast {
        expression: inner, ..
    } = expression
    {
        expression = inner;
    }
    match expression {
        ProgramExpression::Variable(name) => Some(name),
        _ => None,
    }
}

/// A block a call takes for good, as its contract names it.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum GivenBlock {
    Argument(usize),
    /// The block a pointer cell holds, `offset` bytes into an object: the one
    /// an argument points to, when known.
    Inside {
        argument: Option<usize>,
        offset: i64,
    },
    Unknown,
}

/// The parameter of `callee` called `name`. A clause names one as the source
/// spells it.
fn parameter_index(callee: &FunctionContractInterface, name: &BindingName) -> Option<usize> {
    callee.parameters().iter().position(|parameter| {
        parameter.binding_name() == name
            || matches!(name, BindingName::Named(name) if name == parameter.name())
    })
}

/// The variable a member's address starts from.
fn root_of(mut place: &ProgramExpression) -> Option<&BindingName> {
    while let ProgramExpression::Cast {
        expression: pointer,
        ..
    }
    | ProgramExpression::Subobject { pointer, .. }
    | ProgramExpression::PointerOffsetBytes { pointer, .. } = place
    {
        place = pointer;
    }
    match place {
        ProgramExpression::Variable(name) => Some(name),
        _ => None,
    }
}

/// The most pointer cells listed for one clause of a contract.
const MOST_STORED: i64 = 64;

fn cells_stored_by(callee: &FunctionContractInterface) -> StoredCells {
    let mut cells = StoredCells {
        named: Vec::new(),
        unnamed: Vec::new(),
        pointers: Vec::new(),
    };
    let constant = |bound: &ProgramExpression| match bound {
        ProgramExpression::Value(value) => {
            let bits = value.int32_word()?.word32_constant()?;
            Some(i64::from(bits as i32))
        }
        _ => None,
    };
    for (index, parameter) in callee.parameters().iter().enumerate() {
        if parameter.program_type().is_pointer() {
            cells.pointers.push(index);
        }
    }
    let owned = callee.resource_requires().iter().filter_map(|clause| {
        match (clause.access(), clause.term()) {
            (ResourceAccessMode::Own, ResourceTerm::Memory(segment)) => Some(segment),
            _ => None,
        }
    });
    for segment in callee.contract_mutable().iter().chain(owned) {
        crate::instrumentation::record_deterministic_work(1);
        let width = i64::from(segment.element_width);
        // Elements narrower than a pointer hold none.
        if width < POINTER {
            continue;
        }
        let argument = root_of(&segment.base).and_then(|name| parameter_index(callee, name));
        let places = constant_offset(&segment.base)
            .zip(constant(&segment.start).zip(constant(&segment.end)))
            .map(|(offset, (start, end))| (offset + start * width, (end - start) * width / POINTER))
            .filter(|(_, count)| *count <= MOST_STORED);
        match (argument, places) {
            (Some(argument), Some((first, count))) => cells
                .named
                .extend((0..count).map(|at| (argument, first + at * POINTER))),
            _ => cells.unnamed.push(argument),
        }
    }
    cells
}

/// The allocations `callee` consumes and does not hand back, those in the
/// bodies of the resources it consumes included.
pub(super) fn blocks_freed_by(callee: &FunctionContractInterface) -> Vec<GivenBlock> {
    let returned = callee
        .resource_ensures()
        .iter()
        .filter(|clause| clause.access() == ResourceAccessMode::Own)
        .map(|clause| clause.term())
        .collect::<BTreeSet<_>>();
    let mut freed = Vec::new();
    // The resources still to look into, with the blocks their arguments name.
    let mut consumed = Vec::new();
    let of_callee = |name: &BindingName| parameter_index(callee, name).map(GivenBlock::Argument);
    for clause in callee.resource_requires() {
        if clause.role() == ResourceTransferRole::Consume && !returned.contains(clause.term()) {
            take(clause, None, &of_callee, &mut freed, &mut consumed);
        }
    }
    let mut entered = BTreeSet::new();
    while let Some((name, arguments)) = consumed.pop() {
        let Some(definition) = callee
            .composite_resource_definition(name)
            .filter(|definition| definition.may_own_allocation)
            .filter(|_| entered.insert((name, arguments.clone())))
        else {
            continue;
        };
        let names = definition
            .parameters
            .iter()
            .map(ProgramParameter::name)
            .zip(arguments)
            .collect::<BTreeMap<_, _>>();
        let of_resource = |name: &BindingName| match name {
            BindingName::Named(name) => names.get(name.as_str()).copied(),
            _ => None,
        };
        let arms = definition.matched.iter().flat_map(|body| &body.arms);
        for clause in definition
            .contains
            .iter()
            .chain(arms.clone().flat_map(|arm| &arm.contains))
        {
            take(clause, Some(name), &of_resource, &mut freed, &mut consumed);
        }
        for child in definition
            .children
            .iter()
            .chain(arms.flat_map(|arm| &arm.children))
        {
            if child.resource != name {
                let blocks = given_blocks(&child.arguments, &of_resource);
                consumed.push((child.resource.as_str(), blocks));
            }
        }
    }
    freed
}

/// Sorts what `clause` hands over: an allocation goes to `freed`, a resource
/// that may own one to `consumed`.
///
/// `within` is the resource whose body has the clause. The blocks further along
/// a list are in cells the walk has no name for, so it does not enter `within`
/// again. A pass's end refuses those it finds freed.
fn take<'c>(
    clause: &'c ResourceSpec,
    within: Option<&str>,
    stands_for: &dyn Fn(&BindingName) -> Option<GivenBlock>,
    freed: &mut Vec<GivenBlock>,
    consumed: &mut Vec<(&'c str, Vec<GivenBlock>)>,
) {
    crate::instrumentation::record_deterministic_work(1);
    if clause.access() != ResourceAccessMode::Own {
        return;
    }
    let term = match clause.term() {
        ResourceTerm::Instance { resource, .. } => resource,
        term => term,
    };
    match term {
        ResourceTerm::Token {
            name, arguments, ..
        } if name == ResourceFact::ALLOCATION_RESOURCE_NAME => {
            freed.push(given_block(arguments.first(), stands_for));
        }
        ResourceTerm::Composite {
            name, arguments, ..
        } if within != Some(name) => {
            consumed.push((name, given_blocks(arguments, stands_for)));
        }
        _ => {}
    }
}

fn given_blocks(
    pointers: &[SpecExpression],
    stands_for: &dyn Fn(&BindingName) -> Option<GivenBlock>,
) -> Vec<GivenBlock> {
    pointers
        .iter()
        .map(|pointer| given_block(Some(pointer), stands_for))
        .collect()
}

/// The block a contract's pointer expression names.
fn given_block(
    pointer: Option<&SpecExpression>,
    stands_for: &dyn Fn(&BindingName) -> Option<GivenBlock>,
) -> GivenBlock {
    let mut pointer = pointer;
    while let Some(SpecExpression::Cast(inner, _) | SpecExpression::PointerCoercion(inner, _)) =
        pointer
    {
        pointer = Some(inner);
    }
    let Some(SpecExpression::ProgramExpression(pointer)) = pointer else {
        return GivenBlock::Unknown;
    };
    let mut pointer = pointer;
    while let ProgramExpression::Cast { expression, .. } = pointer {
        pointer = expression;
    }
    match pointer {
        ProgramExpression::Variable(name) => stands_for(name).unwrap_or(GivenBlock::Unknown),
        ProgramExpression::TypedLoad { pointer: cell, .. } => {
            let Some(offset) = constant_offset(cell) else {
                return GivenBlock::Unknown;
            };
            let argument = match root_of(cell).and_then(stands_for) {
                Some(GivenBlock::Argument(index)) => Some(index),
                _ => None,
            };
            GivenBlock::Inside { argument, offset }
        }
        _ => GivenBlock::Unknown,
    }
}
