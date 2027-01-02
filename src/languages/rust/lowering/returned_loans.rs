//! References and borrowed iterators can forward a loan and its expiry.
//! Trace copies, reborrows and range conversions, then resolve the call chain
//! once per definition/instance. A crate item's name never grants a loan.
mod declarations;
mod inputs;
mod products;
mod repack;
mod shapes;
use super::*;
use crate::languages::rust::{
    LoanField, LoanInput, LoanProjection, LoanResult, ReturnedLoan, charon, names,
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

/// The library provides the signature. The contract and the caller
/// use the same loan, independent of any implementation's call sites.
#[derive(Clone)]
pub(super) struct Origin<'a> {
    pub loan: ReturnedLoan,
    library: &'a Function,
}

impl<'a> Origin<'a> {
    pub(super) fn library(library: &'a Function) -> Option<Self> {
        Some(Self {
            loan: standard_library::returned_loan(library)?,
            library,
        })
    }
}

/// The open calls that escape a definition. Two branches can return
/// the same permission through different calls. Only their block IDs
/// are local to the proof. Forwarding a call never copies this table.
pub(super) enum Escapes {
    Together(Vec<usize>),
    Alternatives([usize; 2]),
}

impl Escapes {
    fn from_paths(conditional: bool, mut roots: Vec<usize>, children: Vec<usize>) -> Self {
        roots.dedup();
        match roots.as_slice() {
            [left, right] if conditional => Self::Alternatives([*left, *right]),
            _ => {
                roots.extend(children);
                Self::Together(roots)
            }
        }
    }
}

pub(super) struct Resolution<'a> {
    pub result: LoanResult<Origin<'a>>,
    pub escapes: Option<Escapes>,
    pub retired: BTreeMap<usize, Retire>,
    /// The local assigned on disjoint paths of a checked match.
    pub rebuilt: BTreeSet<MirLocalId>,
}

impl<'a> Resolution<'a> {
    fn new(result: LoanResult<Origin<'a>>) -> Self {
        Self {
            result,
            escapes: None,
            retired: BTreeMap::new(),
            rebuilt: BTreeSet::new(),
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
    #[cfg(test)]
    pub fn new(export: &'a RustExport) -> Result<Self, String> {
        Self::with_declarations(export, &Default::default())
    }

    pub(super) fn with_declarations(
        export: &'a RustExport,
        declarations: &super::super::LoanDeclarations,
    ) -> Result<Self, String> {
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
        // Fix the interface before resolving any callers or local defaults.
        let mut definitions = Vec::new();
        let mut inferred = Vec::new();
        for f in &export.functions {
            let declaration = declarations.get(&f.name);
            if let Some(Some(openings)) = declaration {
                let claim = index
                    .declare(f, openings)
                    .map_err(|e| located(&export.logical_source, f, e))?;
                index.returns.insert(f.name.clone(), claim);
                if f.mir.is_some() {
                    definitions.push(f);
                }
            } else if f.core_method.is_none()
                && !f.return_type.is_wide_reference()
                && (matches!(
                    f.return_type,
                    Type::Reference { .. } | Type::Borrowed { .. }
                ) || f.return_type.loan_fields().is_some()
                    || index.carries_loan(&f.return_type))
            {
                if declaration.is_some() {
                    return Err(located(
                        &export.logical_source,
                        f,
                        MISSING_DECLARATION.into(),
                    ));
                }
                inferred.push(f);
            }
        }
        for f in inferred {
            index.resolve(f).map_err(|error| {
                let message = if error == NO_ORIGIN {
                    index.missing_origin(&f.return_type).into()
                } else {
                    error
                };
                located(&export.logical_source, f, message)
            })?;
        }
        for f in definitions {
            index
                .check_definition(f)
                .map_err(|e| located(&export.logical_source, f, e))?;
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
                            if paths.first().is_some_and(|(call, _)| {
                                call.field.is_some() || call.guard.is_some()
                            }) {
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
                    let result_fields = f.return_type.loan_fields();
                    let mut retired = BTreeMap::new();
                    let mut children = Vec::new();
                    let mut roots = Vec::new();
                    let mut fields = Vec::with_capacity(calls.len());
                    let guard = calls[0].0.guard;
                    let mut rebuilt = BTreeSet::new();
                    for mut group in products::by_opening(calls) {
                        let (mut call, name) = group.pop().ok_or(NO_ORIGIN)?;
                        roots.push(call.root());
                        crate::instrumentation::record_deterministic_work(1);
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
                        if !group.is_empty() {
                            let product = self.product(f, callee, &call, group, &mut children)?;
                            call.projection = None;
                            self.forward(
                                f,
                                &mut source,
                                Some(&call),
                                &callee.return_type,
                                &mut retired,
                            )?;
                            source.loan.projection = LoanProjection::Product(Box::new(product));
                            self.specialize_product(f, &mut source)?;
                            fields.push(source);
                            continue;
                        }
                        if call.child.is_some() {
                            return Err(NO_ORIGIN.into());
                        }
                        if guard.is_some() {
                            self.forward(
                                f,
                                &mut source,
                                Some(&call),
                                &f.return_type,
                                &mut retired,
                            )?;
                            fields.push(source);
                            rebuilt.extend(call.rebuilt);
                            continue;
                        }
                        let types = result_fields.ok_or(NO_ORIGIN)?;
                        let index = call.field.ok_or(NO_ORIGIN)?;
                        self.forward(f, &mut source, Some(&call), &types[index], &mut retired)?;
                        let LoanProjection::Path(path) = &mut source.loan.projection else {
                            return Err(NO_ORIGIN.into());
                        };
                        path.fields.insert(
                            0,
                            LoanField {
                                arity: types.len(),
                                index,
                            },
                        );
                        fields.push(source);
                    }
                    let result = if let Some(guard) = guard {
                        choice(guard, fields.try_into().map_err(|_| NO_ORIGIN)?)?
                    } else {
                        check_backings(&fields)?;
                        LoanResult::Fields(fields)
                    };
                    let escapes = Escapes::from_paths(guard.is_some(), roots, children);
                    self.returns.insert(
                        f.name.clone(),
                        Resolution {
                            result,
                            escapes: Some(escapes),
                            rebuilt,
                            retired,
                        },
                    );
                    continue;
                }
                Task::Forward(f, call, source) => (f, call, source),
            };
            let result = self.returns.get(source).ok_or(NO_ORIGIN)?.result.clone();
            let mut resolved = Resolution::new(result);
            if let Some(call) = &forwarding {
                resolved.rebuilt.clone_from(&call.rebuilt);
                resolved.escapes = Some(Escapes::Together(vec![call.root()]));
            }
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
                let result = if let Some(index) = origin.loan.projection.first_field() {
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
            if let LoanResult::Fields(fields) = &resolved.result {
                check_backings(fields)?;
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
        if let Some(call) = call {
            loan.transparent &= call.transparent;
            loan.rebind(&call.inputs)?;
        }
        // A product may have been repacked or reborrowed. Its original
        // companion always accepts the complete product of handles.
        if matches!(loan.projection, LoanProjection::Product(_)) {
            self.specialize_product(f, source)?;
        }
        let loan = &mut source.loan;
        let (result, path) = match &mut loan.projection {
            LoanProjection::Path(path) => (result, Some(path)),
            LoanProjection::Product(group) => (&group.handles, None),
        };
        let ty = element(result, &self.shapes)?;
        // The original interface continues to take its own result type.
        // Recompute the projection at this signature, so forwarding a
        // wrapper never chains the decoders or borrows its MIR.
        let mut companion_type = result.clone();
        if matches!(result, Type::Enum { .. }) || matches!(library.return_type, Type::Enum { .. }) {
            let reference = self.shapes.reference(result)?;
            let carrier =
                self.shapes
                    .opening(&library.return_type, reference, &mut self.extra_enums)?;
            companion_type = match &carrier {
                ProjectionOutput::Field => reference.clone(),
                ProjectionOutput::Repack { ty, .. } => Type::Enum {
                    name: ty.instance.clone(),
                },
            };
            path.ok_or(NO_ORIGIN)?.variants = self.shapes.projection(result, carrier)?;
        }
        let mut operation = generic;
        let single = result.slice_handle().is_some() && library.return_type.split_half().is_some();
        if single {
            names::push_path_segment(&mut operation, "half");
        } else if result.slice_handle().is_some() && library.return_type.slice_handle().is_none() {
            return Err(NO_ORIGIN.into());
        }
        if let Some(call) = call {
            self.retire(f, call, library, loan.receiver, result, retired)?;
        }
        loan.specialize(operation, &ty).ok_or(NO_ORIGIN)?;
        // A generic body may be the only place the observer was called.
        // A caller needs the same read-only interface at its own types.
        let mut pending = loan
            .arguments
            .iter()
            .chain(
                loan.projection
                    .product()
                    .into_iter()
                    .flat_map(|group| &group.components)
                    .filter_map(|part| part.child.as_ref())
                    .flat_map(|child| &child.arguments),
            )
            .collect::<Vec<_>>();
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

    /// Retire unused siblings only in the body that performed a split.
    /// This depends on which handles escape, never on the midpoint.
    fn retire(
        &mut self,
        f: &Function,
        call: &Forwarding,
        library: &Function,
        receiver: usize,
        result: &Type,
        retired: &mut BTreeMap<usize, Retire>,
    ) -> Result<(), String> {
        let Some(index) = call.projection else {
            return if call.nested.is_empty() {
                Ok(())
            } else {
                Err(NO_ORIGIN.into())
            };
        };
        let half = result.split_half().unwrap_or(result);
        let (element, mutable) = half.slice_handle().ok_or(NO_ORIGIN)?;
        let ty = element.resource_type_name().ok_or(NO_ORIGIN)?;
        let single = result.slice_handle().is_some();
        if single || !mutable {
            let mut retire = names::split_type_arguments(&library.name).0;
            names::push_path_segment(&mut retire, "end_half");
            names::push_type_argument(&mut retire, &ty);
            if self.functions.contains_key(retire.as_str()) {
                return Err("colliding Rust loan companion".into());
            }
            let method = library.core_method.as_ref().ok_or(NO_ORIGIN)?;
            self.companions.entry(retire.clone()).or_insert_with(|| {
                let mut receiver = f.parameters[receiver].value_type.clone();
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
                        // A returned pair still ends one half here.
                        half.clone(),
                    ],
                    format!("{method}::end_half"),
                    f.span.clone(),
                )
            });
            retired.insert(call.block, Retire::Root(retire, 1 - index));
        }
        if !call.nested.is_empty() {
            let method = standard_library::nested_split(library).ok_or(NO_ORIGIN)?;
            let mut end = names::qualified_name(method.split("::").chain(["end_half"]));
            names::push_type_argument(&mut end, &ty);
            if self.functions.contains_key(end.as_str()) {
                return Err("colliding Rust loan companion".into());
            }
            self.companions.entry(end.clone()).or_insert_with(|| {
                let mut params = Vec::new();
                if mutable {
                    params.push(f.parameters[receiver].value_type.clone());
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
                if mutable {
                    retired.insert(call.block, Retire::Mutable(end, 1 - index));
                }
            }
        }
        Ok(())
    }
}

fn choice(guard: usize, mut arms: [Origin<'_>; 2]) -> Result<LoanResult<Origin<'_>>, String> {
    let [left, right] = &mut arms;
    left.loan.transparent &= right.loan.transparent;
    if left.loan.snapshot().is_some() != right.loan.snapshot().is_some() {
        return Err(NO_ORIGIN.into());
    }
    if left.loan.snapshot().is_none() && left.loan.receiver != right.loan.receiver {
        return Err(
            "unsupported Rust construct: conditional shared loans require the same backing".into(),
        );
    }
    Ok(LoanResult::Choice { guard, arms })
}

/// Recheck after substitution too. A wrapper can identify parameters
/// which had different positions in the callee's signature.
fn check_backings(fields: &[Origin<'_>]) -> Result<(), String> {
    let mut receivers = BTreeMap::new();
    for origin in fields {
        crate::instrumentation::record_deterministic_work(1);
        let shared = matches!(origin.loan.backing, super::super::LoanBacking::Shared);
        if receivers
            .insert(origin.loan.receiver, shared)
            .is_some_and(|previous| !previous || !shared)
        {
            return Err("unsupported Rust construct: independent mutable loans require distinct vector parameters".into());
        }
    }
    Ok(())
}

/// Only branch on the original value of a boolean parameter. Once an
/// opening precedes the test, the two tags share that opening instead.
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
                return Some((guard, yes, no));
            }
            _ => break,
        }
    }
    None
}

const OPTIONAL_ORIGIN: &str = "unsupported Rust construct: returning a loan inside a value requires a forwarded optional element loan on each path";
const MISSING_DECLARATION: &str =
    "missing returned borrow permissions in the interface: supply the resources consumed at expiry";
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
        if let LoanProjection::Product(product) = &mut self.projection {
            for child in product
                .components
                .iter_mut()
                .filter_map(|part| part.child.as_mut())
            {
                for argument in &mut child.arguments {
                    *argument = argument.substitute(inputs)?;
                }
            }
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
            let Type::Reference { pointee, .. } = shapes.reference(result)? else {
                return Err(NO_ORIGIN.into());
            };
            pointee.as_ref()
        }
        _ => return Err(NO_ORIGIN.into()),
    };
    pointee.resource_type_name().ok_or_else(|| NO_ORIGIN.into())
}

#[derive(Clone, Copy)]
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
    guard: Option<usize>,
    rebuilt: BTreeSet<MirLocalId>,
    field: Option<usize>,
    projection: Option<usize>,
    child: Option<(usize, Vec<LoanInput>)>,
    /// Innermost first. Each entry records the block and the selected
    /// child, or neither child when returning the final pair intact.
    nested: Vec<(usize, Option<usize>)>,
    block: usize,
    inputs: Vec<LoanInput>,
    transparent: bool,
}

impl Forwarding {
    fn root(&self) -> usize {
        self.nested.first().map_or(self.block, |&(block, _)| block)
    }

    fn matches(&self, f: &Function, callee: &Function) -> bool {
        self.inputs.len() == callee.parameters.len()
            && self
                .inputs
                .iter()
                .zip(&callee.parameters)
                .all(|(input, p)| accepts(&p.value_type, input_type(f, input)))
    }
}

struct Trace<'a, 'index> {
    paths: Vec<(Forwarding, &'a str)>,
    inputs: Inputs<'a, 'index>,
}

fn arguments(f: &Function, block: usize) -> Result<&[E], String> {
    let T::Call { arguments, .. } = &f.mir.as_ref().ok_or(NO_ORIGIN)?.blocks[block].terminator
    else {
        return Err(NO_ORIGIN.into());
    };
    Ok(arguments)
}

fn trace_calls<'a, 'index>(
    f: &'a Function,
    functions: &'index BTreeMap<&'a str, &'a Function>,
    shapes: &Shapes<'a>,
) -> Result<Trace<'a, 'index>, String> {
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

    // Freeze the definition index once. A local contract inferred from
    // the body binds the full argument list. For an explicit contract
    // only the escaping storage needs to be identified in this body.
    let trace = |paths, mut definitions: BTreeMap<_, _>| {
        for name in &borrowed {
            definitions.insert(*name, None);
        }
        Trace {
            paths,
            inputs: Inputs::new(f, functions, definitions, results),
        }
    };
    // Resolve each arm against the same definition index. An arm may
    // return the call intact or repackage it with a different tag.
    if matches!(f.return_type, Type::Enum { .. })
        && let Some((guard, yes, no)) = branch(f, mir)
    {
        if definitions.contains_key(&f.parameters[guard].name)
            || borrowed.contains(&f.parameters[guard].name)
        {
            return Err(NO_ORIGIN.into());
        }
        let mut arms = Vec::new();
        for start in [yes, no] {
            let (block, rebuilt) = repack::opening(
                mir,
                functions,
                shapes,
                (start, &mir.return_place, &f.return_type),
                &definitions,
                &borrowed,
            )?;
            let T::Call {
                function: MirCallee::Direct(target),
                owned_arguments,
                ..
            } = &mir.blocks[block].terminator
            else {
                return Err(NO_ORIGIN.into());
            };
            if !owned_arguments.is_empty() {
                return Err(NO_ORIGIN.into());
            }
            arms.push((
                Forwarding {
                    guard: Some(guard),
                    transparent: rebuilt.is_empty(),
                    rebuilt,
                    block,
                    field: None,
                    inputs: Vec::new(),
                    projection: None,
                    child: None,
                    nested: Vec::new(),
                },
                target.as_str(),
            ));
        }
        return Ok(trace(arms, definitions));
    }
    // Index the body once even for an aggregate of independent loans.
    // Two distinct projections may reach the same product. Each
    // (local, projection) is visited once, even through copies.
    let mut visited = BTreeSet::new();
    let mut paths = Vec::new();
    let mut fields = vec![(None, &mir.return_place, &f.return_type, None)];
    'field: while let Some((field, mut name, mut expected, mut projected)) = fields.pop() {
        let mut nested = Vec::new();
        let mut child = None;
        let mut rebuilt = BTreeSet::new();
        let (block, callee) = loop {
            crate::instrumentation::record_deterministic_work(1);
            if borrowed.contains(name) || !visited.insert((name, projected)) {
                return Err(NO_ORIGIN.into());
            }
            if matches!(expected, Type::Enum { .. }) {
                match definitions.get(name) {
                    Some(Some(Definition::Call(_))) => {}
                    Some(Some(Definition::Copy(value))) if local(value).is_some() => {}
                    Some(Some(Definition::Copy(value @ E::EnumConstruct { .. }))) => {
                        let inner = shapes.enclosed(expected, value)?;
                        (expected, name) = inner;
                        continue;
                    }
                    _ => {
                        let (block, places) = repack::opening(
                            mir,
                            functions,
                            shapes,
                            (0, name, expected),
                            &definitions,
                            &borrowed,
                        )?;
                        let T::Call {
                            function: MirCallee::Direct(target),
                            ..
                        } = &mir.blocks[block].terminator
                        else {
                            return Err(NO_ORIGIN.into());
                        };
                        rebuilt = places;
                        break (block, target.as_str());
                    }
                }
            }
            match definitions.get(name).copied().flatten().ok_or(NO_ORIGIN)? {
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
                        break (block, target.as_str());
                    }
                    if &method.return_type != expected {
                        return Err(NO_ORIGIN.into());
                    }
                    if field.is_some()
                        && let Some(receiver) = products::receiver(method)
                    {
                        if child.is_some() {
                            return Err(NO_ORIGIN.into());
                        }
                        child = Some((block, Vec::new()));
                        expected = receiver;
                        name = split_source(
                            arguments.first().ok_or(NO_ORIGIN)?,
                            receiver,
                            &mut projected,
                        )
                        .ok_or(NO_ORIGIN)?;
                        continue;
                    }
                    if !standard_library::forwards_range(method) {
                        break (block, target.as_str());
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
                guard: None,
                rebuilt,
                block,
                field,
                inputs: Vec::new(),
                projection: projected,
                child,
                nested,
                transparent: transparent && calls == 1,
            },
            callee,
        ));
    }
    Ok(trace(paths, definitions))
}

fn trace_result<'a>(
    f: &'a Function,
    functions: &BTreeMap<&'a str, &'a Function>,
    shapes: &Shapes<'a>,
) -> Result<Vec<(Forwarding, &'a str)>, String> {
    let Trace {
        mut inputs,
        mut paths,
    } = trace_calls(f, functions, shapes)?;
    for (path, _) in &mut paths {
        path.inputs = inputs.arguments(arguments(f, path.block)?)?;
        if let Some((block, bound)) = &mut path.child {
            let T::Call {
                arguments,
                owned_arguments,
                ..
            } = &f.mir.as_ref().ok_or(NO_ORIGIN)?.blocks[*block].terminator
            else {
                return Err(NO_ORIGIN.into());
            };
            if !owned_arguments.is_empty() {
                return Err(NO_ORIGIN.into());
            }
            *bound = inputs.arguments(arguments.get(1..).ok_or(NO_ORIGIN)?)?;
        }
    }
    Ok(paths)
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

    fn link_openings(
        export: &mut RustExport,
        declarations: &crate::languages::rust::LoanDeclarations,
    ) {
        let mut methods = BTreeMap::new();
        export.functions.retain(|f| {
            if f.core_method.is_some() {
                methods.insert(f.name.clone(), f.clone());
                false
            } else {
                true
            }
        });
        standard_library::link_openings(
            &export.functions,
            declarations,
            &mut methods,
            &mut Default::default(),
        )
        .unwrap();
        export.functions.extend(methods.into_values());
    }

    #[test]
    fn an_opaque_or_checked_definition_has_the_same_published_loan() {
        use crate::languages::rust::{LoanCall, LoanDeclarations, LoanOpening, LoanTarget};
        let opening = |operation: &str, inputs| -> LoanDeclarations {
            let loan = LoanOpening {
                target: LoanTarget::Result,
                call: LoanCall {
                    operation: operation.into(),
                    inputs,
                },
            };
            BTreeMap::from([("slot".into(), Some(LoanResult::Whole(loan)))]).into()
        };
        for opaque in [true, false] {
            let mut export = return_call_fixture("x");
            let mut slot = wrapper("slot", &library().name);
            if opaque {
                slot.external = true;
                slot.mir = None;
            } else {
                // The index used at the call is not an entry parameter.
                // Proving the contract can require a local computation,
                // but no index crosses the interface for a shared view.
                slot.mir.as_mut().unwrap().blocks[0]
                    .statements
                    .push(S::Assign {
                        target: E::Local { name: "i".into() },
                        value: E::UsizeInteger { value: 0 },
                    });
            }
            // The caller occurs first. The import has no library call
            // when the helper is hidden.
            export.functions = vec![wrapper("caller", "slot"), slot];
            if !opaque {
                export.functions.push(library());
            }
            let missing = BTreeMap::from([("slot".into(), None)]).into();
            assert!(
                FunctionIndex::with_declarations(&export, &missing)
                    .err()
                    .unwrap()
                    .contains(MISSING_DECLARATION)
            );
            let published = opening("Vec::index", vec![LoanInput::Parameter(0)]);
            link_openings(&mut export, &published);
            let index = FunctionIndex::with_declarations(&export, &published).unwrap();
            for name in ["caller", "slot"] {
                let LoanResult::Whole(origin) = &index.returns[name].result else {
                    panic!("one loan")
                };
                assert_eq!(origin.loan.operation, library().name);
                assert!(origin.loan.arguments.is_empty());
                assert!(
                    !origin.loan.transparent,
                    "the contract does not promise an intact transfer"
                );
                assert_eq!(
                    origin.loan.expiry.name(),
                    standard_library::on_expiry(&library()).unwrap()
                );
                assert_eq!(
                    index.returns[name].escapes.is_some(),
                    name == "caller" || !opaque
                );
            }
            for (method, arg) in [
                ("Vec::index_mut", LoanInput::Parameter(1)),
                ("VecDeque::index", LoanInput::Parameter(1)),
                ("Vec::index", LoanInput::Parameter(0)),
            ] {
                let mut wrong = export.clone();
                let declared = opening(method, vec![LoanInput::Parameter(0), arg]);
                link_openings(&mut wrong, &declared);
                assert!(
                    FunctionIndex::with_declarations(&wrong, &declared)
                        .err()
                        .unwrap()
                        .contains("does not match the function signature")
                );
            }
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

    /// Same operation and same evaluated inputs, but independent MIR
    /// calls. Only shared openings can coexist on a single backing.
    fn repeated(count: usize, mutable: bool) -> RustExport {
        let mut op = library();
        if mutable {
            op.core_method = Some("Vec::index_mut".into());
            op.name = names::path_name(&["Vec", "index_mut"]);
            names::push_type_argument(&mut op.name, "u32");
            for ty in [&mut op.parameters[0].value_type, &mut op.return_type] {
                let Type::Reference { mutable, .. } = ty else {
                    unreachable!()
                };
                *mutable = true;
            }
        }
        let mut f = wrapper("repeat", &op.name);
        f.parameters.clone_from(&op.parameters);
        let components = vec![op.return_type.clone(); count];
        f.return_type = Type::Tuple {
            components: components.clone(),
        };
        let mir = f.mir.as_mut().unwrap();
        let call = mir.blocks[0].clone();
        let mut exit = mir.blocks[1].clone();
        let mut fields = Vec::new();
        mir.blocks.clear();
        for i in 0..count {
            let mut block = call.clone();
            let T::Call {
                destination,
                target,
                ..
            } = &mut block.terminator
            else {
                unreachable!()
            };
            *target = i + 1;
            let name: MirLocalId = format!("field{i}").into();
            *destination = Some(name.clone());
            fields.push(E::Local { name });
            mir.blocks.push(block);
        }
        exit.statements.push(S::Assign {
            target: E::Local {
                name: mir.return_place.clone(),
            },
            value: E::TupleConstruct { components, fields },
        });
        mir.blocks.push(exit);
        let mut export = return_call_fixture("x");
        export.functions = vec![f, op];
        export
    }

    #[test]
    fn independent_exclusive_openings_cannot_alias_even_after_substitution() {
        let mut export = repeated(2, true);
        let rejected = |export: &RustExport| {
            let error = FunctionIndex::new(export).err().unwrap();
            assert!(error.contains("distinct vector parameters"), "{error}");
        };
        rejected(&export);
        let f = &mut export.functions[0];
        let mut other = f.parameters[0].clone();
        other.name = "other".into();
        f.parameters.push(other);
        let T::Call { arguments, .. } = &mut f.mir.as_mut().unwrap().blocks[1].terminator else {
            unreachable!()
        };
        arguments[0] = E::Local {
            name: "other".into(),
        };
        let mut relay = wrapper("relay", "repeat");
        relay.return_type = f.return_type.clone();
        relay.parameters[0] = f.parameters[0].clone();
        let T::Call { arguments, .. } = &mut relay.mir.as_mut().unwrap().blocks[0].terminator
        else {
            unreachable!()
        };
        arguments.push(arguments[0].clone());
        FunctionIndex::new(&export).unwrap();
        export.functions.push(relay);
        rejected(&export);
    }

    #[test]
    fn one_split_returns_each_component_once_in_the_parent_order() {
        let half = Type::Borrowed {
            constructor: "SliceMut".into(),
            element: Box::new(Type::U32),
        };
        let components = vec![half.clone(), half.clone()];
        let mut function = names::qualified_name(["Vec", "split_at_mut"]);
        names::push_type_argument(&mut function, "u32");
        let mut split = Function {
            return_type: Type::Tuple {
                components: components.clone(),
            },
            core_method: Some("Vec::split_at_mut".into()),
            external: true,
            mir: None,
            ..wrapper(&function, "")
        };
        let Type::Reference { mutable, .. } = &mut split.parameters[0].value_type else {
            unreachable!()
        };
        *mutable = true;
        let mut both = wrapper("both", &function);
        both.parameters.clone_from(&split.parameters);
        let output = vec![half.clone(), Type::Usize, half];
        both.return_type = Type::Tuple {
            components: output.clone(),
        };
        let mir = both.mir.as_mut().unwrap();
        let T::Call { destination, .. } = &mut mir.blocks[0].terminator else {
            unreachable!()
        };
        *destination = Some("pair".into());
        let project = |index| E::TupleField {
            base: Box::new(E::Local {
                name: "pair".into(),
            }),
            components: components.clone(),
            index,
        };
        mir.blocks[1].statements.push(S::Assign {
            target: E::Local {
                name: mir.return_place.clone(),
            },
            value: E::TupleConstruct {
                components: output,
                fields: vec![project(1), E::Local { name: "i".into() }, project(0)],
            },
        });
        let mut export = return_call_fixture("x");
        export.functions = vec![both, split];
        let index = FunctionIndex::new(&export).unwrap();
        let resolution = &index.returns["both"];
        assert!(resolution.retired.is_empty());
        let [parent] = resolution.result.members() else {
            panic!("one opening")
        };
        let product = parent.loan.projection.product().unwrap();
        assert_eq!(
            product
                .components
                .iter()
                .map(|part| part.field)
                .collect::<Vec<_>>(),
            [2, 0]
        );
        assert!(product.snapshot.is_none());

        // A repeated half is not a permutation. The missing half
        // cannot be recovered from the receiver or a second reference.
        let mir = export.functions[0].mir.as_mut().unwrap();
        let S::Assign {
            value: E::TupleConstruct { fields, .. },
            ..
        } = &mut mir.blocks[1].statements[0]
        else {
            unreachable!()
        };
        fields[2] = project(1);
        assert!(FunctionIndex::new(&export).is_err());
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
    fn different_getters_can_establish_the_same_returned_permission() {
        use crate::languages::rust::{LoanCall, LoanDeclarations, LoanOpening, LoanTarget};
        // The body calls get(i) and repackages the optional reference.
        // The public read permission has the same expiry as first().
        let mut export = remapped(2);
        let view = LoanOpening {
            target: LoanTarget::Result,
            call: LoanCall {
                operation: "Vec::first".into(),
                inputs: vec![LoanInput::Parameter(0)],
            },
        };
        let declarations: LoanDeclarations =
            BTreeMap::from([("reply".into(), Some(LoanResult::Whole(view)))]).into();
        link_openings(&mut export, &declarations);
        let index = FunctionIndex::with_declarations(&export, &declarations).unwrap();
        let LoanResult::Whole(origin) = &index.returns["reply"].result else {
            panic!("one projection")
        };
        assert_eq!(origin.library.core_method.as_deref(), Some("Vec::first"));
        assert!(origin.loan.arguments.is_empty());
        assert!(!index.returns["reply"].rebuilt.is_empty());
    }

    // A reference from indexing is the whole result of the opening
    // call. Every alternative must supply it, even an alternative the
    // wrapper does not construct in its own body.
    fn indexed_reply(n: usize) -> RustExport {
        let mut export = remapped(n);
        let index = library();
        let reply = export.enums.last_mut().unwrap();
        for variant in &mut reply.variants[..n] {
            variant.fields.insert(0, index.return_type.clone());
        }
        let mut f = wrapper("reply", &index.name);
        f.return_type = Type::Enum {
            name: reply.name.clone(),
        };
        let mir = f.mir.as_mut().unwrap();
        let T::Call { destination, .. } = &mut mir.blocks[0].terminator else {
            unreachable!()
        };
        *destination = Some("slot".into());
        mir.blocks[1].statements.push(S::Assign {
            target: E::Local {
                name: mir.return_place.clone(),
            },
            value: E::EnumConstruct {
                name: reply.name.clone(),
                variant: "Item".into(),
                fields: vec![
                    E::Local { name: "i".into() },
                    E::Local {
                        name: "slot".into(),
                    },
                ],
            },
        });
        export.functions = vec![f, index];
        export
    }

    #[test]
    fn an_indexed_loan_requires_a_total_projection_of_the_original_reference() {
        let mut export = indexed_reply(2);
        FunctionIndex::new(&export).unwrap();
        for invalid in [
            Type::Usize,
            Type::Reference {
                mutable: true,
                pointee: Box::new(Type::U32),
            },
            Type::Reference {
                mutable: false,
                pointee: Box::new(Type::Usize),
            },
        ] {
            export.enums.last_mut().unwrap().variants[1].fields[0] = invalid;
            assert!(FunctionIndex::new(&export).is_err());
        }
        let mut export = indexed_reply(2);
        let mir = export.functions[0].mir.as_mut().unwrap();
        let S::Assign {
            value: E::EnumConstruct { fields, .. },
            ..
        } = &mut mir.blocks[1].statements[0]
        else {
            unreachable!()
        };
        fields[1] = E::Local {
            name: "other".into(),
        };
        assert!(FunctionIndex::new(&export).is_err());
    }

    #[test]
    fn a_variant_cannot_hide_two_simultaneous_origins_or_change_the_pointee() {
        for second in [Type::U32, Type::Usize] {
            let mut export = remapped(2);
            let variants = &mut export.enums.last_mut().unwrap().variants;
            let index = if second == Type::U32 { 2 } else { 1 };
            variants[index].fields.push(Type::Reference {
                mutable: false,
                pointee: Box::new(second),
            });
            assert!(
                FunctionIndex::new(&export)
                    .err()
                    .unwrap()
                    .contains(OPTIONAL_ORIGIN)
            );
        }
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
