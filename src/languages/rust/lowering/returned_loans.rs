//! References and borrowed iterators can forward a loan and its expiry.
//! Trace copies, reborrows and range conversions, then resolve the call chain
//! once per definition/instance. A crate item's name never grants a loan.
mod inputs;
use super::*;
use crate::languages::rust::{
    LoanInput, LoanResult, ReturnedLoan, charon, names,
    schema::{MirStatement as S, MirTerminator as T},
    standard_library,
};
use inputs::Inputs;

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
}

impl<'a> Resolution<'a> {
    fn new(result: LoanResult<Origin<'a>>) -> Self {
        Self {
            result,
            retired: BTreeMap::new(),
        }
    }
}

pub(super) struct FunctionIndex<'a> {
    pub carriers: BTreeSet<&'a str>,
    pub functions: BTreeMap<&'a str, &'a Function>,
    pub returns: BTreeMap<String, Resolution<'a>>,
    pub companions: BTreeMap<String, Function>,
}

/// Index borrowed fields from the source types before boxes and
/// references are lowered to identical pointer types. Follow reverse
/// containment edges so declaration order and nesting do not matter.
fn carriers(export: &RustExport) -> BTreeSet<&str> {
    let mut parents = BTreeMap::<&str, Vec<&str>>::new();
    let mut pending = Vec::new();
    for item in &export.enums {
        for field in item.variants.iter().flat_map(|v| &v.fields) {
            crate::instrumentation::record_deterministic_work(1);
            match field {
                Type::Reference { .. } if !field.is_wide_reference() => {
                    pending.push(item.name.as_str())
                }
                Type::Enum { name } => parents.entry(name).or_default().push(&item.name),
                _ => {}
            }
        }
    }
    let mut result = BTreeSet::new();
    while let Some(name) = pending.pop() {
        crate::instrumentation::record_deterministic_work(1);
        if result.insert(name)
            && let Some(outer) = parents.remove(name)
        {
            pending.extend(outer);
        }
    }
    result
}

impl<'a> FunctionIndex<'a> {
    pub fn new(export: &'a RustExport) -> Result<Self, String> {
        let mut index = Self {
            carriers: carriers(export),
            functions: BTreeMap::new(),
            returns: BTreeMap::new(),
            companions: BTreeMap::new(),
        };
        for f in &export.functions {
            // Resolve split pairs and optional references below. Other
            // aggregates cannot forward a loan.
            if f.core_method.is_none()
                && (matches!(&f.return_type, Type::Borrowed {constructor, ..} if !matches!(constructor.as_str(), "Iter" | "IterMut" | "SliceRef" | "SliceMut"))
                    || matches!(&f.return_type, Type::Enum {name} if index.carriers.contains(name.as_str()) && f.return_type.optional_loan_element().is_none()))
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
            ) || f.return_type.split_half().is_some()
                || f.return_type.optional_loan_element().is_some())
                && !f.return_type.is_wide_reference()
                && f.core_method.is_none()
                && !index.returns.contains_key(&f.name)
            {
                index.resolve(f).map_err(|e| {
                    let message = if e == NO_ORIGIN
                        && (f.return_type.slice_handle().is_some() || f.return_type.split_half().is_some())
                    {
                        "unsupported Rust construct: each returned split field must have a vector origin and a captured midpoint".into()
                    } else if e == NO_ORIGIN && matches!(f.return_type, Type::Borrowed { .. }) {
                        "unsupported Rust construct: a returned iterator must forward a single loan with its original arguments".into()
                    } else if e == NO_ORIGIN && f.return_type.optional_loan_element().is_some() {
                        OPTIONAL_ORIGIN.into()
                    } else { e };
                    located(&export.logical_source, f, message)
                })?;
            }
        }
        Ok(index)
    }

    /// Index a direct two-arm return before resolving generic instances.
    /// Each arm must write the return place and go straight to the exit.
    fn choice(&mut self, f: &'a Function) -> Result<(), String> {
        if f.return_type.optional_loan_element().is_none() {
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
                            component: false,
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
            Pair(&'a Function, (Forwarding, &'a str), (Forwarding, &'a str)),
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
                            let (call, source) = returned_call(f, &self.functions)?;
                            if call.component {
                                let (right, other) = trace_result(f, &self.functions, 1)?;
                                pending.push(Task::Pair(f, (call, source), (right, other)));
                                pending.push(Task::Visit(
                                    *self.functions.get(other).ok_or(NO_ORIGIN)?,
                                ));
                                pending.push(Task::Visit(
                                    *self.functions.get(source).ok_or(NO_ORIGIN)?,
                                ));
                                continue;
                            }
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
                Task::Pair(f, (call, source), (right, other)) => {
                    let mut retired = BTreeMap::new();
                    let left = self.component(f, call, source, &mut retired)?;
                    let right = self.component(f, right, other, &mut retired)?;
                    if left.block == right.block || left.loan.receiver == right.loan.receiver {
                        return Err("unsupported Rust construct: returned split fields require distinct vector parameters".into());
                    }
                    self.returns.insert(
                        f.name.clone(),
                        Resolution {
                            result: LoanResult::Fields([left, right]),
                            retired,
                        },
                    );
                    continue;
                }
                Task::Forward(f, call, source) => (f, call, source),
            };
            let result = self.returns.get(source).ok_or(NO_ORIGIN)?.result.clone();
            let mut resolved = Resolution::new(result);
            let (origins, result_type) = match &mut resolved.result {
                LoanResult::Whole(origin) => (std::slice::from_mut(origin), &f.return_type),
                LoanResult::Fields(fields) => {
                    if forwarding
                        .as_ref()
                        .is_some_and(|c| c.projection.is_some() || !c.nested.is_empty())
                    {
                        return Err(NO_ORIGIN.into());
                    }
                    (
                        fields.as_mut_slice(),
                        f.return_type.split_half().ok_or(NO_ORIGIN)?,
                    )
                }
                LoanResult::Choice { guard, arms } => {
                    if let Some(call) = &forwarding {
                        *guard = parameter_at(&call.inputs, *guard)?;
                    }
                    (arms.as_mut_slice(), &f.return_type)
                }
            };
            for origin in origins {
                self.forward(
                    f,
                    origin,
                    forwarding.as_ref(),
                    result_type,
                    &mut resolved.retired,
                )?;
            }
            self.returns.insert(f.name.clone(), resolved);
        }
        Ok(())
    }

    fn component(
        &mut self,
        f: &Function,
        call: Forwarding,
        name: &str,
        retired: &mut BTreeMap<usize, Retire>,
    ) -> Result<Origin<'a>, String> {
        let callee = *self.functions.get(name).ok_or(NO_ORIGIN)?;
        let LoanResult::Whole(origin) = &self.returns.get(name).ok_or(NO_ORIGIN)?.result else {
            return Err(NO_ORIGIN.into());
        };
        if !call.matches(f, callee) || origin.library.return_type.split_half().is_none() {
            return Err(NO_ORIGIN.into());
        }
        let mut source = origin.clone();
        let result = f.return_type.split_half().ok_or(NO_ORIGIN)?;
        self.forward(f, &mut source, Some(&call), result, retired)?;
        Ok(source)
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
        if arguments != [element(library)?] {
            return Err(NO_ORIGIN.into());
        }
        source.block = call.map(|c| c.nested.first().map_or(c.block, |&(block, _)| block));
        if let Some(call) = call {
            loan.transparent &= call.transparent;
            loan.rebind(&call.inputs)?;
        }
        let ty = element(f)?;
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
            && (single || library.core_method.as_deref() == Some("Vec::split_at"))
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
                charon::core_declaration(
                    &retire,
                    Type::Unit,
                    [
                        ("v", receiver),
                        ("mid", Type::Usize),
                        // A returned pair still ends one half here.
                        ("slot", result.split_half().unwrap_or(result).clone()),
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
            let (owner, method) = if mutable {
                ("SliceMut", "split_at_mut")
            } else {
                ("SliceRef", "split_at")
            };
            let mut end = names::qualified_name([owner, method, "end_half"]);
            names::push_type_argument(&mut end, &ty);
            if self.functions.contains_key(end.as_str()) {
                return Err("colliding Rust loan companion".into());
            }
            self.companions.entry(end.clone()).or_insert_with(|| {
                let mut params = Vec::new();
                if mutable {
                    params.push(("v", f.parameters[loan.receiver].value_type.clone()));
                }
                params.push(("slot", half.clone()));
                charon::core_declaration(
                    &end,
                    Type::Unit,
                    params,
                    format!("{owner}::{method}::end_half"),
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
                instance.return_type = result.clone();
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

fn element(f: &Function) -> Result<String, String> {
    let pointee = match &f.return_type {
        Type::Reference { pointee, .. } => pointee.as_ref(),
        Type::Borrowed { element, .. } => element.as_ref(),
        Type::Tuple { .. } => {
            f.return_type
                .split_half()
                .and_then(Type::slice_handle)
                .ok_or(NO_ORIGIN)?
                .0
        }
        Type::Enum { .. } => {
            return f
                .return_type
                .optional_loan_element()
                .ok_or_else(|| NO_ORIGIN.into());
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
pub(super) fn local(mut expr: &E) -> Option<&MirLocalId> {
    loop {
        crate::instrumentation::record_deterministic_work(1);
        match expr {
            E::Local { name } => return Some(name),
            E::Borrow { place, .. } => {
                let E::Deref { reference, .. } = place.as_ref() else {
                    return None;
                };
                expr = reference;
            }
            _ => return None,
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
    component: bool,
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

fn returned_call<'a>(
    f: &'a Function,
    functions: &BTreeMap<&str, &Function>,
) -> Result<(Forwarding, &'a str), String> {
    trace_result(f, functions, 0)
}

fn trace_result<'a>(
    f: &'a Function,
    functions: &BTreeMap<&str, &Function>,
    field: usize,
) -> Result<(Forwarding, &'a str), String> {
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
    let mut borrowed = Vec::new();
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
                borrowed.push(name);
            }
            pending.extend(charon::expression_children(expr));
        }
    }
    let mut name = &mir.return_place;
    let mut expected = &f.return_type;
    // Walk each definition once, retaining the split edges up to the
    // vector origin. Only the root arguments survive at the caller.
    let mut nested = Vec::new();
    let mut projected = None;
    let mut component = false;
    let (block, callee, arguments) = loop {
        crate::instrumentation::record_deterministic_work(1);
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
                if matches!(
                    method.core_method.as_deref(),
                    Some("SliceRef::split_at" | "SliceMut::split_at_mut")
                ) {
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
            Definition::Copy(E::TupleConstruct { components, fields })
                if !component
                    && fields.len() == 2
                    && matches!(expected, Type::Tuple {components: types} if types == components) =>
            {
                expected = expected.split_half().ok_or(NO_ORIGIN)?;
                component = true;
                name = split_source(&fields[field], expected, &mut projected).ok_or(NO_ORIGIN)?;
            }
            Definition::Copy(value) => {
                name = split_source(value, expected, &mut projected).ok_or(NO_ORIGIN)?
            }
        }
    };
    // Invalidate only the inputs used for substitution. The loan checker
    // still needs the opening call to diagnose exchanged result handles.
    for name in borrowed {
        definitions.insert(name, None);
    }
    let inputs = Inputs::new(f, functions, definitions, results).arguments(arguments)?;
    Ok((
        Forwarding {
            block,
            inputs,
            component,
            projection: projected,
            nested,
            transparent: transparent && calls == 1,
        },
        callee,
    ))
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
                reference(Type::Vec {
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

    mod scaling_tests {
        include!("../../../scaling_tests/languages/rust/lowering/returned_loans.rs");
    }
}
