//! References and borrowed iterators can forward a loan and its expiry.
//! Trace copies, reborrows and range conversions, then resolve the call chain
//! once per definition/instance. A crate item's name never grants a loan.
mod inputs;
mod repack;
mod shapes;
use super::*;
use crate::languages::rust::{
    LoanInput, LoanResult, ReturnedLoan, charon, names,
    schema::{MirStatement as S, MirTerminator as T},
    standard_library,
};
use inputs::Inputs;
use shapes::{Shapes, carriers};

/// Permissions to close at one split on the path to the returned slice.
#[derive(Clone)]
pub(super) enum Retire {
    Root(String, usize),
    Shared(String, Option<usize>),
    Mutable(String, usize),
}

/// Only resolution needs the source declaration and the block that
/// produced this loan. The contract and the caller use the same loan.
#[derive(Clone)]
pub(super) struct Origin<'a> {
    pub loan: ReturnedLoan,
    pub block: Option<usize>,
    library: &'a Function,
}

impl<'a> Origin<'a> {
    pub(super) fn library(library: &'a Function) -> Option<Self> {
        Some(Self {
            loan: standard_library::returned_loan(library)?,
            block: None,
            library,
        })
    }
}

/// Retired siblings belong to the definition. Forwarding a loan never
/// copies the callee's block table, even for deeply nested splits.
pub(super) struct Resolution<'a> {
    pub result: LoanResult<Origin<'a>>,
    pub retired: BTreeMap<usize, Retire>,
    /// The local assigned on disjoint paths of a checked match.
    pub rebuilt: Option<MirLocalId>,
}

impl<'a> Resolution<'a> {
    fn new(result: LoanResult<Origin<'a>>) -> Self {
        Self {
            result,
            retired: BTreeMap::new(),
            rebuilt: None,
        }
    }
}

pub(super) struct FunctionIndex<'a> {
    pub carriers: BTreeMap<&'a str, bool>,
    shapes: Shapes<'a>,
    pub extra_enums: BTreeMap<String, super::super::schema::Enum>,
    pub functions: BTreeMap<&'a str, &'a Function>,
    pub returns: BTreeMap<String, Resolution<'a>>,
    pub companions: BTreeMap<String, Function>,
}

impl<'a> FunctionIndex<'a> {
    pub fn new(export: &'a RustExport) -> Result<Self, String> {
        let carriers = carriers(export);
        let mut index = Self {
            shapes: Shapes::new(export, &carriers),
            carriers,
            extra_enums: BTreeMap::new(),
            functions: BTreeMap::new(),
            returns: BTreeMap::new(),
            companions: BTreeMap::new(),
        };
        for f in &export.functions {
            if f.core_method.is_none()
                && matches!(&f.return_type, Type::Borrowed {constructor, ..} if standard_library::handle(constructor).is_none())
            {
                return Err(located(
                    &export.logical_source,
                    f,
                    "unsupported Rust construct: returning a loan inside a value".into(),
                ));
            }
            if index.functions.insert(&f.name, f).is_some() {
                return Err("duplicate Rust function name".into());
            }
            if let Some(origin) = Origin::library(f) {
                index
                    .returns
                    .insert(f.name.clone(), Resolution::new(LoanResult::Whole(origin)));
            }
        }
        for f in &export.functions {
            if f.core_method.is_none() && f.instance_of.is_none() {
                index.choice(f).map_err(|error| {
                    located(
                        &export.logical_source,
                        f,
                        if error == NO_ORIGIN {
                            OPTIONAL_ORIGIN.into()
                        } else {
                            error
                        },
                    )
                })?;
            }
        }
        for f in &export.functions {
            if (matches!(
                f.return_type,
                Type::Reference { .. } | Type::Borrowed { .. }
            ) || f.return_type.loan_fields().is_some()
                || index.carries_loan(&f.return_type))
                && !f.return_type.is_wide_reference()
                && f.core_method.is_none()
                && !index.returns.contains_key(&f.name)
            {
                index.resolve(f).map_err(|error| {
                    let message = if error == NO_ORIGIN {
                        index.missing_origin(&f.return_type).into()
                    } else {
                        error
                    };
                    located(&export.logical_source, f, message)
                })?;
            }
        }
        Ok(index)
    }

    fn missing_origin(&self, ty: &Type) -> &'static str {
        if ty.slice_handle().is_some()
            || ty
                .loan_fields()
                .is_some_and(|fields| fields.iter().any(|field| field.slice_handle().is_some()))
        {
            "unsupported Rust construct: each returned split field must have a vector origin and a captured midpoint"
        } else if ty.loan_fields().is_some() {
            "unsupported Rust construct: each borrowed field of a returned tuple must forward a loan with a recoverable origin"
        } else if matches!(ty, Type::Borrowed { .. }) {
            "unsupported Rust construct: a returned iterator must forward a single loan with its original arguments"
        } else if self.carries_loan(ty) {
            OPTIONAL_ORIGIN
        } else {
            NO_ORIGIN
        }
    }

    fn carries_loan(&self, ty: &Type) -> bool {
        matches!(ty, Type::Enum { name } if self.carriers.contains_key(name.as_str()))
    }

    /// Index a direct two-arm return before resolving generic instances.
    /// Each arm must write the return place and go straight to the exit.
    fn choice(&mut self, f: &'a Function) -> Result<(), String> {
        if !self.carries_loan(&f.return_type) {
            return Ok(());
        }
        let Some(mir) = &f.mir else { return Ok(()) };
        let Some((guard, yes, no)) = branch(f, mir) else {
            return Ok(());
        };
        let mut inputs = Inputs::new(f, &self.functions, BTreeMap::new(), BTreeMap::new());
        let mut arm = |start: usize| -> Result<Origin<'a>, String> {
            let mut block = start;
            let mut loan = None;
            for _ in 0..mir.blocks.len() {
                crate::instrumentation::record_deterministic_work(1);
                let node = mir.blocks.get(block).ok_or(NO_ORIGIN)?;
                match &node.terminator {
                    T::Goto { target } => block = *target,
                    T::Call {
                        function: MirCallee::Direct(name),
                        arguments,
                        destination: Some(dest),
                        target,
                        owned_arguments,
                        ..
                    } if loan.is_none()
                        && dest == &mir.return_place
                        && owned_arguments.is_empty() =>
                    {
                        let callee = *self.functions.get(name.as_str()).ok_or(NO_ORIGIN)?;
                        let LoanResult::Whole(origin) =
                            &self.returns.get(name).ok_or(NO_ORIGIN)?.result
                        else {
                            return Err(NO_ORIGIN.into());
                        };
                        if callee.core_method.is_none()
                            || callee.return_type != f.return_type
                            || !origin.loan.forwardable()
                        {
                            return Err(NO_ORIGIN.into());
                        }
                        let call = Forwarding {
                            field: None,
                            rebuilt: None,
                            projection: None,
                            nested: Vec::new(),
                            block,
                            inputs: inputs.arguments(arguments)?,
                            transparent: true,
                        };
                        if !call.matches(f, callee) {
                            return Err(NO_ORIGIN.into());
                        }
                        let mut source = origin.clone();
                        source.block = Some(block);
                        source.loan.rebind(&call.inputs)?;
                        loan = Some(source);
                        block = *target;
                    }
                    T::Return => return loan.ok_or_else(|| NO_ORIGIN.into()),
                    _ => break,
                }
            }
            Err(NO_ORIGIN.into())
        };
        let left = arm(yes)?;
        let right = arm(no)?;
        if left.block == right.block
            || left.loan.snapshot().is_some() != right.loan.snapshot().is_some()
        {
            return Err(NO_ORIGIN.into());
        }
        // A projected view has one statically named backing. Mutable
        // owners can instead be packaged in conditional resources.
        if left.loan.snapshot().is_none() && left.loan.receiver != right.loan.receiver {
            return Err(
                "unsupported Rust construct: conditional shared loans require the same backing"
                    .into(),
            );
        }
        let choice = LoanResult::Choice {
            guard,
            arms: [left, right],
        };
        self.returns.insert(f.name.clone(), Resolution::new(choice));
        Ok(())
    }

    /// Resolve dependencies before composing argument maps. A constructed
    /// pair has two dependencies, which can be the same helper. Memoize
    /// each completed definition independently of source order.
    fn resolve(&mut self, f: &'a Function) -> Result<(), String> {
        enum Task<'a> {
            Visit(&'a Function),
            Forward(&'a Function, Option<Forwarding>, &'a str),
            Fields(&'a Function, Vec<(Forwarding, &'a str)>),
        }
        let mut pending = vec![Task::Visit(f)];
        let mut seen = BTreeSet::new();
        while let Some(task) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            let (f, forwarding, source) = match task {
                Task::Visit(f) => {
                    if self.returns.contains_key(&f.name) {
                        continue;
                    }
                    if !seen.insert(&f.name) {
                        return Err("unsupported Rust construct: recursive reference loan".into());
                    }
                    let (call, source) = match f.instance_of.as_deref() {
                        Some(generic) => (None, generic),
                        None => {
                            let mut paths = trace_result(f, &self.functions, &self.shapes)?;
                            if paths.first().is_some_and(|(call, _)| call.field.is_some()) {
                                let targets = paths
                                    .iter()
                                    .map(|(_, name)| {
                                        self.functions.get(name).copied().ok_or(NO_ORIGIN)
                                    })
                                    .collect::<Result<Vec<_>, _>>()?;
                                pending.push(Task::Fields(f, paths));
                                pending.extend(targets.into_iter().rev().map(Task::Visit));
                                continue;
                            }
                            let (call, source) = paths.pop().ok_or(NO_ORIGIN)?;
                            (Some(call), source)
                        }
                    };
                    let callee = self.functions.get(source).copied().ok_or(NO_ORIGIN)?;
                    let compatible = match &call {
                        Some(call) => call.matches(f, callee),
                        None => f.parameters.len() == callee.parameters.len(),
                    };
                    if !compatible {
                        return Err(NO_ORIGIN.into());
                    }
                    pending.push(Task::Forward(f, call, source));
                    pending.push(Task::Visit(callee));
                    continue;
                }
                Task::Fields(f, calls) => {
                    let mut retired = BTreeMap::new();
                    let mut fields = Vec::with_capacity(calls.len());
                    let mut blocks = BTreeSet::new();
                    let mut receivers = BTreeSet::new();
                    let types = f.return_type.loan_fields().ok_or(NO_ORIGIN)?;
                    for (call, name) in calls {
                        crate::instrumentation::record_deterministic_work(1);
                        let index = call.field.ok_or(NO_ORIGIN)?;
                        let callee = *self.functions.get(name).ok_or(NO_ORIGIN)?;
                        let LoanResult::Whole(origin) =
                            &self.returns.get(name).ok_or(NO_ORIGIN)?.result
                        else {
                            return Err(NO_ORIGIN.into());
                        };
                        if !call.matches(f, callee) {
                            return Err(NO_ORIGIN.into());
                        }
                        let mut source = origin.clone();
                        self.forward(f, &mut source, Some(&call), &types[index], &mut retired)?;
                        if !blocks.insert(source.block) || !receivers.insert(source.loan.receiver) {
                            return Err("unsupported Rust construct: independent borrowed fields require distinct vector parameters".into());
                        }
                        source.loan.path.steps.insert(
                            0,
                            super::super::LoanStep::Field {
                                arity: types.len(),
                                index,
                            },
                        );
                        fields.push(source);
                    }
                    self.returns.insert(
                        f.name.clone(),
                        Resolution {
                            result: LoanResult::Fields(fields),
                            rebuilt: None,
                            retired,
                        },
                    );
                    continue;
                }
                Task::Forward(f, call, source) => (f, call, source),
            };
            let result = self.returns.get(source).ok_or(NO_ORIGIN)?.result.clone();
            let mut resolved = Resolution::new(result);
            resolved.rebuilt = forwarding.as_ref().and_then(|c| c.rebuilt.clone());
            let origins = match &mut resolved.result {
                LoanResult::Whole(origin) => std::slice::from_mut(origin),
                LoanResult::Fields(fields) => {
                    if forwarding
                        .as_ref()
                        .is_some_and(|c| c.projection.is_some() || !c.nested.is_empty())
                    {
                        return Err(NO_ORIGIN.into());
                    }
                    fields.as_mut_slice()
                }
                LoanResult::Choice { guard, arms } => {
                    if let Some(call) = &forwarding {
                        *guard = parameter_at(&call.inputs, *guard)?;
                    }
                    arms.as_mut_slice()
                }
            };
            for origin in origins {
                let result = if let Some(index) = origin.loan.path.field() {
                    let Type::Tuple { components } = &f.return_type else {
                        return Err(NO_ORIGIN.into());
                    };
                    components.get(index).ok_or(NO_ORIGIN)?
                } else {
                    &f.return_type
                };
                self.forward(
                    f,
                    origin,
                    forwarding.as_ref(),
                    result,
                    &mut resolved.retired,
                )?;
            }
            self.returns.insert(f.name.clone(), resolved);
        }
        Ok(())
    }

    /// Compose one arm's argument map at this link. Callers never have
    /// to walk the definitions behind their callee.
    fn forward(
        &mut self,
        f: &Function,
        source: &mut Origin<'a>,
        call: Option<&Forwarding>,
        result: &Type,
        retired: &mut BTreeMap<usize, Retire>,
    ) -> Result<(), String> {
        let library = source.library;
        let loan = &mut source.loan;
        // A cursor's item also depends on the live range and its saved
        // cursor. A single forwarded call cannot export that second loan.
        if !loan.forwardable() {
            return Err("unsupported Rust construct: returning a loan inside a value with a detached backing".into());
        }
        let (generic, arguments) = names::split_type_arguments(&library.name);
        if arguments != [element(&library.return_type, &self.shapes)?] {
            return Err(NO_ORIGIN.into());
        }
        source.block = call.map(|c| c.nested.first().map_or(c.block, |&(block, _)| block));
        if let Some(call) = call {
            loan.transparent &= call.transparent;
            loan.rebind(&call.inputs)?;
        }
        let ty = element(result, &self.shapes)?;
        // The original interface continues to take its own result type.
        // Recompute the projection at this signature, so forwarding a
        // wrapper never chains the decoders or borrows its MIR.
        let mut companion_type = result.clone();
        if let Type::Enum { name } = &library.return_type {
            let slot = self.shapes.path(result)?;
            let carrier = self
                .shapes
                .opening(name, slot.reference, &mut self.extra_enums)?;
            companion_type = Type::Enum {
                name: carrier.instance.clone(),
            };
            slot.project_into(&mut loan.path, carrier);
        }
        let mut operation = generic.clone();
        let single = result.slice_handle().is_some();
        if single {
            if library.return_type.split_half().is_none() {
                return Err(NO_ORIGIN.into());
            }
            names::push_path_segment(&mut operation, "half");
        }
        if let Some(call) = call
            && let Some(index) = call.projection
            && (single
                || matches!(loan.backing, super::super::LoanBacking::Shared)
                    && standard_library::nested_split(library).is_some())
        {
            let mut retire = generic.clone();
            names::push_path_segment(&mut retire, "end_half");
            names::push_type_argument(&mut retire, &ty);
            if self.functions.contains_key(retire.as_str()) {
                return Err("colliding Rust loan companion".into());
            }
            let method = library.core_method.as_ref().ok_or(NO_ORIGIN)?;
            self.companions.entry(retire.clone()).or_insert_with(|| {
                let mut receiver = f.parameters[loan.receiver].value_type.clone();
                if let (
                    Type::Reference { mutable, .. },
                    Type::Reference {
                        mutable: actual, ..
                    },
                ) = (&library.parameters[0].value_type, &mut receiver)
                {
                    *actual = *mutable;
                }
                charon::generic_declaration(
                    &retire,
                    Type::Unit,
                    [
                        receiver,
                        Type::Usize,
                        // A returned pair still ends one half here.
                        result.split_half().unwrap_or(result).clone(),
                    ],
                    format!("{method}::end_half"),
                    f.span.clone(),
                )
            });
            retired.insert(call.block, Retire::Root(retire, 1 - index));
        }
        if let Some(call) = call
            && !call.nested.is_empty()
        {
            let half = result.split_half().unwrap_or(result);
            let (_, mutable) = half.slice_handle().ok_or(NO_ORIGIN)?;
            let method = standard_library::nested_split(library).ok_or(NO_ORIGIN)?;
            let mut end = names::qualified_name(method.split("::").chain(["end_half"]));
            names::push_type_argument(&mut end, &ty);
            if self.functions.contains_key(end.as_str()) {
                return Err("colliding Rust loan companion".into());
            }
            self.companions.entry(end.clone()).or_insert_with(|| {
                let mut params = Vec::new();
                if mutable {
                    params.push(f.parameters[loan.receiver].value_type.clone());
                }
                params.push(half.clone());
                charon::generic_declaration(
                    &end,
                    Type::Unit,
                    params,
                    format!("{method}::end_half"),
                    f.span.clone(),
                )
            });
            for &(block, selected) in &call.nested {
                crate::instrumentation::record_deterministic_work(1);
                let unused = selected.map(|i| 1 - i);
                if mutable {
                    // The split consumes its parent permission.
                    if let Some(index) = unused {
                        retired.insert(block, Retire::Mutable(end.clone(), index));
                    }
                } else {
                    retired.insert(block, Retire::Shared(end.clone(), unused));
                }
            }
            if !single {
                // A returned pair restores the vector with both children.
                // No retired_half token crosses this boundary.
                let index = call.projection.ok_or(NO_ORIGIN)?;
                if mutable {
                    retired.insert(call.block, Retire::Mutable(end, 1 - index));
                }
            }
        }
        loan.specialize(operation, &ty);
        // A generic body may be the only place the observer was called.
        // A caller needs the same read-only interface at its own types.
        let mut pending = loan.arguments.iter().collect::<Vec<_>>();
        while let Some(input) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            match input {
                LoanInput::Observed { receiver, observer } => {
                    let parameter = &f.parameters[*receiver];
                    let name = observer.instance(&parameter.value_type).ok_or(NO_ORIGIN)?;
                    if let Some(existing) = self.functions.get(name.as_str()) {
                        if standard_library::LoanObserver::resolve(existing) != Some(*observer) {
                            return Err("colliding Rust loan observer".into());
                        }
                    } else {
                        self.companions
                            .entry(name)
                            .or_insert_with_key(|name| observer.declaration(name, parameter));
                    }
                }
                LoanInput::Computed(expr) => pending.extend([&expr.left, &expr.right]),
                _ => {}
            }
        }
        let expiry = loan.expiry.name();
        // A generic call may be the only use of this element type.
        // Declare its companion just once, at the concrete input types.
        if let Some(existing) = self.functions.get(expiry) {
            if standard_library::library_generic(existing).is_none() {
                return Err("colliding Rust loan companion".into());
            }
        } else {
            self.companions.entry(expiry.to_owned()).or_insert_with(|| {
                let mut instance = library.clone();
                instance.return_type = companion_type;
                if single {
                    instance.core_method.as_mut().unwrap().push_str("::half");
                }
                for (parameter, argument) in instance.parameters.iter_mut().zip(loan.inputs()) {
                    let mut ty = input_type(f, &argument).clone();
                    // A shared reborrow of a mutable input still uses
                    // the operation's shared companion.
                    if let (
                        Type::Reference { mutable, .. },
                        Type::Reference {
                            mutable: actual, ..
                        },
                    ) = (&parameter.value_type, &mut ty)
                    {
                        *actual = *mutable;
                    }
                    parameter.value_type = ty;
                }
                charon::expiry_declaration(&instance, loan)
            });
        }
        Ok(())
    }
}

fn branch(f: &Function, mir: &super::super::schema::MirBody) -> Option<(usize, usize, usize)> {
    let mut block = 0;
    for _ in 0..mir.blocks.len() {
        crate::instrumentation::record_deterministic_work(1);
        match &mir.blocks.get(block)?.terminator {
            T::Goto { target } => block = *target,
            T::If {
                condition,
                then_target,
                else_target,
            } => {
                let (test, yes, no) = match condition {
                    E::Not { value } => (value.as_ref(), *else_target, *then_target),
                    _ => (condition, *then_target, *else_target),
                };
                let id = local(test)?;
                let guard = f
                    .parameters
                    .iter()
                    .position(|p| &p.name == id && p.value_type == Type::Bool)?;
                if mir.blocks.iter().flat_map(|b| &b.statements).any(|s| {
                    !matches!(
                        s,
                        S::Site { .. } | S::BeginStorage { .. } | S::EndStorage { .. }
                    )
                }) {
                    return None;
                }
                return Some((guard, yes, no));
            }
            _ => break,
        }
    }
    None
}

const OPTIONAL_ORIGIN: &str = "unsupported Rust construct: returning a loan inside a value requires a forwarded optional element loan on each path";
const NO_ORIGIN: &str = "unsupported Rust construct: a returned reference must forward a single loan with arguments recoverable from entry parameters, read-only observations and usize arithmetic";

fn parameter_at(inputs: &[LoanInput], index: usize) -> Result<usize, String> {
    match inputs.get(index) {
        Some(LoanInput::Parameter(parameter)) => Ok(*parameter),
        _ => Err(NO_ORIGIN.into()),
    }
}

impl ReturnedLoan {
    fn rebind(&mut self, inputs: &[LoanInput]) -> Result<(), String> {
        self.receiver = parameter_at(inputs, self.receiver)?;
        for argument in &mut self.arguments {
            *argument = argument.substitute(inputs)?;
        }
        Ok(())
    }
}

fn input_type<'a>(f: &'a Function, input: &LoanInput) -> &'a Type {
    match input {
        LoanInput::Parameter(index) => &f.parameters[*index].value_type,
        LoanInput::Usize(_) | LoanInput::Observed { .. } | LoanInput::Computed(_) => &Type::Usize,
    }
}

fn accepts(expected: &Type, input: &Type) -> bool {
    input == expected
        || matches!((expected, input),
        (Type::Reference { mutable: false, pointee: target },
         Type::Reference { mutable: true, pointee }) if target == pointee)
}

fn element(result: &Type, shapes: &Shapes<'_>) -> Result<String, String> {
    let pointee = match result {
        Type::Reference { pointee, .. } => pointee.as_ref(),
        Type::Borrowed { element, .. } => element.as_ref(),
        Type::Tuple { .. } => {
            result
                .split_half()
                .and_then(Type::slice_handle)
                .ok_or(NO_ORIGIN)?
                .0
        }
        Type::Enum { .. } => {
            let Type::Reference { pointee, .. } = shapes.path(result)?.reference else {
                return Err(NO_ORIGIN.into());
            };
            pointee.as_ref()
        }
        _ => return Err(NO_ORIGIN.into()),
    };
    pointee.resource_type_name().ok_or_else(|| NO_ORIGIN.into())
}

enum Definition<'a> {
    Copy(&'a E),
    Call(usize),
}

/// Only a copy or move of the handle or a reborrow of its whole referent
/// identifies the same slot. Reading through it, or taking a field
/// address, does not transfer the loan to the result.
pub(super) fn local(expr: &E) -> Option<&MirLocalId> {
    match reborrowed(expr) {
        E::Local { name } => Some(name),
        _ => None,
    }
}

fn reborrowed(mut expr: &E) -> &E {
    loop {
        crate::instrumentation::record_deterministic_work(1);
        if let E::Borrow { place, .. } = expr
            && let E::Deref { reference, .. } = place.as_ref()
        {
            expr = reference;
        } else {
            return expr;
        }
    }
}

/// A selected half can be copied to a local or appear directly as
/// the next split's receiver after MIR temporary substitution.
fn split_source<'a>(
    value: &'a E,
    expected: &Type,
    projected: &mut Option<usize>,
) -> Option<&'a MirLocalId> {
    if let E::TupleField {
        base,
        components,
        index,
    } = value
        && projected.is_none()
        && expected.slice_handle().is_some()
        && *index < 2
        && matches!(components.as_slice(), [a,b] if a == expected && b == expected)
    {
        *projected = Some(*index);
        local(base)
    } else {
        local(value)
    }
}

struct Forwarding {
    rebuilt: Option<MirLocalId>,
    field: Option<usize>,
    projection: Option<usize>,
    /// Innermost first. Each entry records the block and the selected
    /// child, or neither child when returning the final pair intact.
    nested: Vec<(usize, Option<usize>)>,
    block: usize,
    inputs: Vec<LoanInput>,
    transparent: bool,
}

impl Forwarding {
    fn matches(&self, f: &Function, callee: &Function) -> bool {
        self.inputs.len() == callee.parameters.len()
            && self
                .inputs
                .iter()
                .zip(&callee.parameters)
                .all(|(input, p)| accepts(&p.value_type, input_type(f, input)))
    }
}

fn trace_result<'a>(
    f: &'a Function,
    functions: &BTreeMap<&str, &Function>,
    shapes: &Shapes<'_>,
) -> Result<Vec<(Forwarding, &'a str)>, String> {
    let mir = f.mir.as_ref().ok_or(NO_ORIGIN)?;
    let mut definitions = BTreeMap::new();
    let mut results = BTreeMap::new();
    let mut define = |name, value| {
        definitions
            .entry(name)
            .and_modify(|old| *old = None)
            .or_insert(Some(value));
    };
    // Only direct forwarding can keep the operation's intact transfer.
    // A store, another call (including drop), or any other computation
    // requires a fresh proof of the output and can change its contents.
    let mut transparent = true;
    let mut calls = 0;
    let mut pending = Vec::new();
    let mut borrowed = BTreeSet::new();
    for (block, node) in mir.blocks.iter().enumerate() {
        crate::instrumentation::record_deterministic_work(1);
        for statement in &node.statements {
            crate::instrumentation::record_deterministic_work(1);
            pending.extend(charon::statement_expressions(statement));
            match statement {
                S::Assign {
                    target: E::Local { name },
                    value,
                    ..
                } => {
                    transparent = transparent && local(value).is_some();
                    define(name, Definition::Copy(value));
                }
                S::Site { .. } | S::BeginStorage { .. } | S::EndStorage { .. } => {}
                _ => transparent = false,
            }
        }
        match &node.terminator {
            T::Call {
                destination: Some(name),
                owned_arguments,
                ..
            } => {
                transparent &= owned_arguments.is_empty();
                calls += 1;
                define(name, Definition::Call(block));
            }
            T::Call {
                result: Some(id),
                function,
                ..
            } => {
                transparent = false;
                if results.insert(*id, (block, function)).is_some() {
                    return Err(NO_ORIGIN.into());
                }
            }
            T::Return | T::Goto { .. } | T::Unreachable => {}
            _ => transparent = false,
        }
        // A write through an alias has no assignment to the local itself.
        // Record direct mutable borrows of the place. Reborrowing
        // through a reference (`&mut *v`) leaves the reference unchanged.
        pending.extend(charon::terminator_expressions(&node.terminator));
        while let Some(expr) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            if let E::Borrow {
                place,
                value_type: Type::Reference { mutable: true, .. },
            } = expr
                && let E::Local { name } = place.as_ref()
            {
                borrowed.insert(name);
            }
            pending.extend(charon::expression_children(expr));
        }
    }
    // Index the body once even for an aggregate of independent loans.
    // Removing a visited definition both detects cycles and prevents two
    // fields from independently forwarding the same opening.
    let mut paths = Vec::new();
    let mut fields = vec![(None, &mir.return_place, &f.return_type, None)];
    'field: while let Some((field, mut name, mut expected, mut projected)) = fields.pop() {
        let mut nested = Vec::new();
        let mut rebuilt = None;
        let (block, callee, arguments) = loop {
            crate::instrumentation::record_deterministic_work(1);
            if matches!(expected, Type::Enum { .. }) {
                if borrowed.contains(name) {
                    return Err(NO_ORIGIN.into());
                }
                match definitions.get(name) {
                    Some(Some(Definition::Call(_))) => {}
                    Some(Some(Definition::Copy(value))) if local(value).is_some() => {}
                    Some(Some(Definition::Copy(value @ E::EnumConstruct { .. }))) => {
                        let inner = shapes.enclosed(expected, value)?;
                        definitions.remove(name);
                        (expected, name) = inner;
                        continue;
                    }
                    _ => {
                        let block = repack::opening(
                            mir,
                            functions,
                            shapes,
                            (name, expected),
                            &definitions,
                            &borrowed,
                        )?;
                        let T::Call {
                            function: MirCallee::Direct(target),
                            arguments,
                            ..
                        } = &mir.blocks[block].terminator
                        else {
                            return Err(NO_ORIGIN.into());
                        };
                        rebuilt = Some(name.clone());
                        break (block, target.as_str(), arguments);
                    }
                }
            }
            match definitions.remove(name).flatten().ok_or(NO_ORIGIN)? {
                Definition::Call(block) => {
                    // slice::iter reuses its input loan. Follow the actual MIR
                    // operand back to the call that suspended the vector.
                    let T::Call {
                        function: MirCallee::Direct(target),
                        arguments,
                        ..
                    } = &mir.blocks[block].terminator
                    else {
                        return Err(NO_ORIGIN.into());
                    };
                    let method = functions.get(target.as_str()).ok_or(NO_ORIGIN)?;
                    if standard_library::is_nested_split(method) {
                        let half = method.return_type.split_half().ok_or(NO_ORIGIN)?;
                        let selected = if projected.is_some() {
                            half
                        } else {
                            &method.return_type
                        };
                        if selected != expected {
                            return Err(NO_ORIGIN.into());
                        }
                        let [receiver, _] = arguments.as_slice() else {
                            return Err(NO_ORIGIN.into());
                        };
                        nested.push((block, projected.take()));
                        expected = half;
                        name = split_source(receiver, expected, &mut projected).ok_or(NO_ORIGIN)?;
                        continue;
                    }
                    if projected.is_some() {
                        if method.return_type.split_half() != Some(expected) {
                            return Err(NO_ORIGIN.into());
                        }
                        break (block, target.as_str(), arguments);
                    }
                    if &method.return_type != expected {
                        return Err(NO_ORIGIN.into());
                    }
                    if !standard_library::forwards_range(method) {
                        break (block, target.as_str(), arguments);
                    }
                    let ([receiver], [parameter]) =
                        (arguments.as_slice(), method.parameters.as_slice())
                    else {
                        return Err(NO_ORIGIN.into());
                    };
                    expected = &parameter.value_type;
                    name = local(receiver).ok_or(NO_ORIGIN)?;
                }
                Definition::Copy(E::TupleConstruct {
                    components,
                    fields: values,
                }) if field.is_none()
                    && components.len() == values.len()
                    && expected.loan_fields() == Some(components.as_slice()) =>
                {
                    for (index, (component, value)) in
                        components.iter().zip(values).enumerate().rev()
                    {
                        crate::instrumentation::record_deterministic_work(1);
                        if component.is_scalar() {
                            continue;
                        }
                        let mut selected = None;
                        let source =
                            split_source(value, component, &mut selected).ok_or(NO_ORIGIN)?;
                        fields.push((Some(index), source, component, selected));
                    }
                    continue 'field;
                }
                Definition::Copy(value) => {
                    name = split_source(value, expected, &mut projected).ok_or(NO_ORIGIN)?
                }
            }
        };
        paths.push((
            Forwarding {
                rebuilt,
                block,
                field,
                inputs: Vec::new(),
                projection: projected,
                nested,
                transparent: transparent && calls == 1,
            },
            callee,
            arguments,
        ));
    }
    // Invalidate only the inputs used for substitution. The loan checker
    // still needs the opening call to diagnose exchanged result handles.
    for name in borrowed {
        definitions.insert(name, None);
    }
    let mut inputs = Inputs::new(f, functions, definitions, results);
    paths
        .into_iter()
        .map(|(mut trace, callee, arguments)| {
            trace.inputs = inputs.arguments(arguments)?;
            Ok((trace, callee))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::languages::rust::{
        schema::{MirBlock, Place, Span},
        test_support::{mir_function, return_call_fixture},
    };

    fn wrapper(name: &str, target: &str) -> Function {
        let reference = |value| Type::Reference {
            mutable: false,
            pointee: Box::new(value),
        };
        let place = |name: &str, value_type| Place {
            name: name.into(),
            value_type,
            span: Span { line: 1, column: 1 },
        };
        let parameters = vec![
            place(
                "v",
                reference(Type::Collection {
                    constructor: "Vec".into(),
                    element: Box::new(Type::U32),
                }),
            ),
            place("i", Type::Usize),
        ];
        let block = |terminator| MirBlock {
            statements: vec![],
            terminator,
            terminator_site: None,
        };
        let call = T::Call {
            function: target.into(),
            arguments: parameters
                .iter()
                .map(|p| E::Local {
                    name: p.name.clone(),
                })
                .collect(),
            owned_arguments: vec![],
            destination: Some("__rust_mir_0".into()),
            result: None,
            target: 1,
        };
        Function {
            return_type: reference(Type::U32),
            ..mir_function(
                name,
                parameters,
                vec![],
                vec![block(call), block(T::Return)],
            )
        }
    }

    fn library() -> Function {
        let mut name = names::path_name(&["Vec", "index"]);
        names::push_type_argument(&mut name, "u32");
        Function {
            core_method: Some("Vec::index".into()),
            external: true,
            mir: None,
            ..wrapper(&name, "")
        }
    }

    #[test]
    fn returning_a_reference_requires_one_resolved_loan() {
        let mut export = return_call_fixture("x");
        let operation = library();
        let mut f = wrapper("slot", &operation.name);
        let mir = f.mir.as_mut().unwrap();
        mir.blocks[1].statements.push(S::Assign {
            target: E::Local {
                name: mir.return_place.clone(),
            },
            value: E::Local {
                name: "alternative".into(),
            },
        });
        export.functions = vec![operation, f];
        assert!(
            FunctionIndex::new(&export)
                .err()
                .unwrap()
                .contains(NO_ORIGIN)
        );
        export.functions = vec![wrapper("a", "b"), wrapper("b", "a")];
        assert!(
            FunctionIndex::new(&export)
                .err()
                .unwrap()
                .contains("recursive reference loan")
        );
        let mut impostor = library();
        impostor.core_method = None;
        export.functions = vec![wrapper("slot", &impostor.name), impostor];
        assert!(
            FunctionIndex::new(&export)
                .err()
                .unwrap()
                .contains(NO_ORIGIN)
        );
    }

    fn remapped(n: usize) -> RustExport {
        use crate::languages::rust::schema::{Enum, SwitchCase, SwitchLabel, Variant};
        let mut export = return_call_fixture("x");
        let mut get = library();
        get.core_method = Some("Vec::get".into());
        get.name = names::path_name(&["Vec", "get"]);
        names::push_type_argument(&mut get.name, "u32");
        let reference = get.return_type.clone();
        let original = names::option_type_name("&u32");
        get.return_type = Type::Enum {
            name: original.clone(),
        };
        let variant = |name: &str, fields| Variant {
            name: name.into(),
            fields,
            field_names: vec![],
        };
        export.enums.push(Enum {
            name: original.clone(),
            has_drop: false,
            generic: Some("Option".into()),
            arguments: vec![reference.clone()],
            variants: vec![
                variant("None", vec![]),
                variant("Some", vec![reference.clone()]),
            ],
        });
        let mut variants = (0..n)
            .map(|i| variant(&format!("Other{i}"), vec![Type::Usize]))
            .collect::<Vec<_>>();
        variants.push(variant("Item", vec![Type::Usize, reference]));
        export.enums.push(Enum {
            name: "Reply".into(),
            has_drop: false,
            generic: None,
            arguments: vec![],
            variants,
        });
        let mut f = wrapper("reply", &get.name);
        f.return_type = Type::Enum {
            name: "Reply".into(),
        };
        let mir = f.mir.as_mut().unwrap();
        let T::Call { destination, .. } = &mut mir.blocks[0].terminator else {
            unreachable!()
        };
        *destination = Some("slot".into());
        let slot = E::Local {
            name: "slot".into(),
        };
        mir.blocks[1].terminator = T::Switch {
            scrutinee: slot.clone(),
            cases: vec![SwitchCase {
                label: SwitchLabel::Variant {
                    name: "Some".into(),
                },
                target: 2,
            }],
            otherwise: Some(3),
        };
        let arm = |variant: &str, fields| MirBlock {
            statements: vec![S::Assign {
                target: E::Local {
                    name: mir.return_place.clone(),
                },
                value: E::EnumConstruct {
                    name: "Reply".into(),
                    variant: variant.into(),
                    fields,
                },
            }],
            terminator: T::Return,
            terminator_site: None,
        };
        let i = E::Local { name: "i".into() };
        mir.blocks.push(arm(
            "Item",
            vec![
                i.clone(),
                E::EnumField {
                    base: Box::new(slot),
                    name: original,
                    variant: "Some".into(),
                    index: 0,
                },
            ],
        ));
        mir.blocks.push(arm("Other0", vec![i]));
        export.functions = vec![f, get];
        export
    }

    #[test]
    fn a_remapped_loan_requires_the_matching_tag_and_exact_payload() {
        for mutation in 0..3 {
            let mut export = remapped(2);
            let mir = export.functions[0].mir.as_mut().unwrap();
            if mutation == 0 {
                mir.blocks.swap(2, 3);
            } else {
                let S::Assign {
                    value: E::EnumConstruct { fields, .. },
                    ..
                } = &mut mir.blocks[2].statements[0]
                else {
                    unreachable!()
                };
                let E::EnumField { base, index, .. } = &mut fields[1] else {
                    unreachable!()
                };
                if mutation == 1 {
                    **base = E::Local {
                        name: "other".into(),
                    };
                } else {
                    *index = 1;
                }
            }
            assert!(
                FunctionIndex::new(&export)
                    .err()
                    .unwrap()
                    .contains(OPTIONAL_ORIGIN)
            );
        }
    }

    mod scaling_tests {
        include!("../../../scaling_tests/languages/rust/lowering/returned_loans.rs");
    }
}
