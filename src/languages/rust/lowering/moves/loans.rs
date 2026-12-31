//! Scoped loans returned by library operations and user functions. Rust
//! has already checked the borrow. Preserve the evaluated arguments and
//! returned pointer for the companion, even across reassignment.
use super::*;
use crate::languages::rust::{
    LoanBacking, LoanInput, LoanOperator, LoanPath, LoanProjection, LoanResult, ReturnedLoan,
    borrow_frontiers::MirPoint,
    charon::{expression_children, statement_expressions, terminator_expressions},
    standard_library::LoanObserver,
};

/// One open loan, keyed by the MIR block whose terminator produced it.
struct Loan<'a> {
    callee: &'a Function,
    // DFS postorder puts each dependent loan before its inputs at expiry.
    order: usize,
    parents: BTreeSet<usize>,
    captures: Vec<Option<u32>>,
    observations: BTreeMap<(usize, LoanObserver), u32>,
    snapshots: Vec<(usize, u32)>,
    slot: u32,
    /// The root receiver's saved step, inherited on a single parent edge.
    inherited: Option<u32>,
    result: LoanResult<BoundLoan<'a>>,
    /// Each returned handle keeps the backing of its own root, even
    /// when the user reorders the handles or interleaves other fields.
    roots: BTreeMap<usize, usize>,
}

/// The call site binds the description to evaluated operands. The
/// operation, receiver and backing still belong to the definition.
struct BoundLoan<'a> {
    loan: &'a ReturnedLoan,
    inputs: Vec<ProgramExpression>,
    slot: Option<ProgramExpression>,
    before: Option<u32>,
    descriptor: Option<u32>,
    children: Vec<ProgramStatement>,
}

#[derive(Default)]
pub(super) struct Loans<'a> {
    opened: BTreeMap<usize, Loan<'a>>,
    returned: Vec<usize>,
    ending: BTreeMap<MirPoint, Vec<usize>>,
    edges: BTreeMap<(usize, usize), Vec<usize>>,
}

fn operand(step: u32) -> ProgramExpression {
    ProgramExpression::StepResult {
        step,
        origin: StepOrigin::Value("Rust operand"),
        ends: true,
    }
}

/// Build expiry arguments in reverse use order. Only the final read
/// releases an operand, even when two different expressions share it.
/// These are pure values of the saved operands. The actual computation
/// and all its panic checks remain in the verified Rust body.
fn expiry_input(
    input: &LoanInput,
    capture: &mut impl FnMut(usize, Option<LoanObserver>) -> ProgramExpression,
) -> Result<ProgramExpression, String> {
    crate::instrumentation::record_deterministic_work(1);
    match input {
        LoanInput::Parameter(position) => Ok(capture(*position, None)),
        LoanInput::Observed { receiver, observer } => Ok(capture(*receiver, Some(*observer))),
        LoanInput::Usize(value) => Ok(crate::kernel::program_expression::uint64_literal(*value)),
        LoanInput::Computed(expr) => {
            let right = expiry_input(&expr.right, capture)?;
            let left = expiry_input(&expr.left, capture)?;
            let operator = match expr.operator {
                LoanOperator::Add => "add",
                LoanOperator::Subtract => "sub",
                LoanOperator::Multiply => "mul",
                LoanOperator::Divide => "div",
                LoanOperator::Remainder => "rem",
            };
            binary_value(operator, &Type::Usize, &Type::Usize, left, right)
        }
    }
}

/// The opening result can have a different set of constructors from the
/// returned value. Project only through the active variants. Rebuild the
/// original result for its existing expiry contract, including on a miss.
fn expiry_result(
    path: &LoanPath,
    mut result: &Type,
    mut value: ProgramExpression,
) -> Result<ProgramExpression, String> {
    for field in &path.fields {
        crate::instrumentation::record_deterministic_work(1);
        let Type::Tuple { components } = result else {
            return Err("expected a tuple loan result".into());
        };
        result = components
            .get(field.index)
            .ok_or("missing loan result field")?;
        value = ProgramExpression::EnumField {
            value: Box::new(value),
            variant: crate::program_types::tuples::type_name(field.arity),
            index: field.index,
        };
    }
    let Some(variants) = &path.variants else {
        return Ok(value);
    };
    let carrier = &variants.carrier;
    let nodes = &variants.nodes;
    let InterfaceType::Parameter(source) = scalar_type(result)? else {
        return Err("expected Rust enum loan result".into());
    };
    let mut types = vec![source.algebraic_type().clone()];
    let mut fields = Vec::with_capacity(nodes.len());
    for (id, branch) in nodes.iter().enumerate() {
        crate::instrumentation::record_deterministic_work(1 + branch.cases.len());
        let ty = types.get(id).ok_or("missing Rust loan match type")?.clone();
        if ty.variants().len() != branch.cases.len() {
            return Err("mismatched Rust loan match declaration".into());
        }
        for (variant, case) in ty.variants().iter().zip(branch.cases.iter()) {
            if let ProjectionCase::Nested { field, node } = *case {
                if node != types.len() {
                    return Err("invalid Rust loan match order".into());
                }
                let inner = variant
                    .fields
                    .get(field)
                    .and_then(|field| ty.resolve_nested_type(field))
                    .ok_or("missing Rust loan field type")?;
                types.push(inner.clone());
            }
        }
        fields.push((ty, branch.cases.clone()));
    }
    Ok(ProgramExpression::EnumProject {
        value: Box::new(value),
        projection: std::sync::Arc::new(EnumProjection {
            path: fields,
            output: ImportedTypes::get(&carrier.instance)?,
            wrap: carrier.present.clone(),
            otherwise: carrier.absent.clone(),
        }),
    })
}

/// Reconstruct a product in the original opening's order. A direct
/// component comes from the returned tuple. A child has hidden its
/// receiver, whose value comes from the read-only descriptor instead.
/// Bind backwards, just as for independent roots. In execution order
/// each child restores its component before the parent closes.
fn bind_product(
    group: &crate::languages::rust::LoanProduct,
    owner: usize,
    slot: u32,
    descriptor: Option<u32>,
    read: &mut impl FnMut(u32) -> ProgramExpression,
    capture: &mut impl FnMut(usize, Option<LoanObserver>) -> u32,
) -> Result<(ProgramExpression, Vec<ProgramStatement>), String> {
    let Type::Tuple { components } = &group.handles else {
        return Err("missing Rust loan product".into());
    };
    let result = |value, index| ProgramExpression::EnumField {
        value: Box::new(value),
        index,
        variant: crate::program_types::tuples::type_name(group.arity),
    };
    let handle = |value, index| tuples::tuple_field(value, components, index);
    let mut values = Vec::new();
    for (index, part) in group.components.iter().enumerate().rev() {
        crate::instrumentation::record_deterministic_work(1);
        values.push(if part.child.is_some() {
            handle(
                read(descriptor.ok_or("missing Rust loan descriptor")?),
                index,
            )?
        } else {
            result(read(slot), part.field)
        });
    }
    values.reverse();
    let mut children = Vec::new();
    for (index, part) in group.components.iter().enumerate().rev() {
        let Some(child) = &part.child else { continue };
        let mut args = vec![result(read(slot), part.field)];
        if child.inherited {
            args.push(read(capture(owner, None)));
        }
        for input in child.arguments.iter().rev() {
            args.push(expiry_input(input, &mut |i, obs| read(capture(i, obs)))?);
        }
        args.push(handle(
            read(descriptor.ok_or("missing Rust loan descriptor")?),
            index,
        )?);
        args.reverse();
        children.push(program_call(&child.expiry, args));
    }
    children.reverse();
    let product = tuples::tuple_value(tuples::tuple_type(components)?, components.len(), values);
    Ok((product, children))
}

impl<'a> Loan<'a> {
    fn bind(
        order: usize,
        slot: u32,
        callee: &'a Function,
        result: &'a LoanResult<returned_loans::Origin<'_>>,
        mut next: impl FnMut() -> u32,
    ) -> Result<Self, String> {
        let mut captures = vec![None; callee.parameters.len()];
        let mut observations = BTreeMap::new();
        let mut snapshots = Vec::new();
        let mut saved = BTreeMap::new();
        if let LoanResult::Choice { guard, .. } = result {
            captures[*guard] = Some(next());
        }
        let mut bind = |index: usize, used: &mut BTreeSet<u32>| -> Result<_, String> {
            let loan = &result.members()[index].loan;
            let mut read = |step| {
                if used.insert(step) {
                    operand(step)
                } else {
                    observe_operand(operand(step))
                }
            };
            let descriptor = loan
                .projection
                .product()
                .and_then(|group| group.snapshot.as_ref())
                .map(|_| next());
            let mut capture = |position: usize, observer| match observer {
                Some(observer) => *observations
                    .entry((position, observer))
                    .or_insert_with(&mut next),
                None => *captures[position].get_or_insert_with(&mut next),
            };
            let mut inputs = Vec::new();
            if !loan.detached() {
                for argument in loan.inputs().rev() {
                    inputs.push(expiry_input(&argument, &mut |i, obs| {
                        read(capture(i, obs))
                    })?);
                }
                inputs.reverse();
            }
            let (slot, children) = match &loan.projection {
                LoanProjection::Product(group) => {
                    let (value, children) = bind_product(
                        group,
                        loan.receiver,
                        slot,
                        descriptor,
                        &mut read,
                        &mut capture,
                    )?;
                    (Some(value), children)
                }
                LoanProjection::Path(path) => (
                    loan.expiry
                        .uses_result()
                        .then(|| expiry_result(path, &callee.return_type, read(slot)))
                        .transpose()?,
                    Vec::new(),
                ),
            };
            let before = loan.snapshot().map(|receiver| {
                *saved.entry(receiver).or_insert_with(|| {
                    let step = next();
                    snapshots.push((receiver, step));
                    step
                })
            });
            Ok(BoundLoan {
                loan,
                inputs,
                slot,
                before,
                descriptor,
                children,
            })
        };
        // Independent fields expire in order. Bind backwards so the last
        // use of the tuple and each shared scalar consumes it. Alternative
        // paths each have their own last use of the same captures.
        let result = match result {
            LoanResult::Whole(_) => LoanResult::Whole(bind(0, &mut BTreeSet::new())?),
            LoanResult::Fields(fields) => {
                let mut used = BTreeSet::new();
                let mut bound = (0..fields.len())
                    .rev()
                    .map(|i| bind(i, &mut used))
                    .collect::<Result<Vec<_>, String>>()?;
                bound.reverse();
                snapshots.reverse();
                LoanResult::Fields(bound)
            }
            LoanResult::Choice { guard, .. } => LoanResult::Choice {
                guard: *guard,
                arms: [
                    bind(0, &mut BTreeSet::new())?,
                    bind(1, &mut BTreeSet::new())?,
                ],
            },
        };
        let mut roots = BTreeMap::new();
        if let LoanResult::Fields(fields) = &result {
            for (index, bound) in fields.iter().enumerate() {
                crate::instrumentation::record_deterministic_work(1);
                if let LoanProjection::Product(product) = &bound.loan.projection {
                    for part in &product.components {
                        roots.insert(part.field, index);
                    }
                } else if let Some(field) = bound.loan.projection.first_field() {
                    roots.insert(field, index);
                }
            }
        }
        Ok(Self {
            roots,
            callee,
            order,
            parents: BTreeSet::new(),
            captures,
            observations,
            snapshots,
            slot,
            inherited: None,
            result,
        })
    }

    /// Only a direct library call can require a hidden parent argument
    /// or detach its result from the receiver.
    fn whole(&self) -> Option<&BoundLoan<'a>> {
        match &self.result {
            LoanResult::Whole(loan) => Some(loan),
            _ => None,
        }
    }

    fn finish(&self) -> ProgramStatement {
        let finish = |bound: &BoundLoan<'_>| {
            let arguments = bound
                .inputs
                .iter()
                .cloned()
                .chain(self.inherited.map(|step| observe_operand(operand(step))))
                .chain(bound.slot.clone())
                .chain(bound.before.map(operand))
                .collect();
            let close = program_call(bound.loan.expiry.name(), arguments);
            bound
                .children
                .iter()
                .rev()
                .fold(close, |rest, child| program_seq(child.clone(), rest))
        };
        match &self.result {
            LoanResult::Whole(loan) => finish(loan),
            LoanResult::Fields(fields) => fields
                .iter()
                .map(finish)
                .reduce(program_seq)
                .expect("a returned product has at least one loan"),
            LoanResult::Choice {
                guard,
                arms: [yes, no],
            } => program_if(
                operand(self.captures[*guard].expect("captured guard")),
                finish(yes),
                finish(no),
            ),
        }
    }

    /// A child needs an already captured mutable root. A nested split
    /// passes that step along unchanged. A product selects by result path.
    fn backing(&self, field: Option<usize>) -> Result<(&Type, u32), String> {
        let bound = match &self.result {
            LoanResult::Whole(loan) => loan,
            LoanResult::Fields(fields) => field
                .and_then(|i| self.roots.get(&i).copied())
                .map(|i| &fields[i])
                .ok_or("unsupported Rust construct: ambiguous split field")?,
            LoanResult::Choice { .. } => {
                return Err("unsupported Rust construct: ambiguous backing loan".into());
            }
        };
        if let LoanBacking::Inherited(ty) = &bound.loan.backing {
            return Ok((ty, self.inherited.ok_or("missing inherited backing")?));
        }
        let receiver = bound
            .loan
            .snapshot()
            .ok_or("missing Rust backing loan snapshot")?;
        let saved = self.captures[receiver].ok_or("missing Rust backing loan receiver")?;
        Ok((&self.callee.parameters[receiver].value_type, saved))
    }
}

/// A product has a single call lifetime. Preserve each field's selector
/// through local copies so its children can find their own backing.
fn loan_field(value: &E, fields: &BTreeMap<MirLocalId, usize>) -> Option<usize> {
    match value {
        E::TupleField { index, .. } => Some(*index),
        // A reference to a local that holds one field.
        E::Borrow { place, .. }
            if matches!(place.as_ref(), E::Local { .. } | E::TupleField { .. }) =>
        {
            loan_field(place, fields)
        }
        _ => fields.get(returned_loans::local(value)?).copied(),
    }
}

impl<'a> Loans<'a> {
    pub(super) fn analyze(
        cx: &mut Context<'a>,
        mir: &MirBody,
        flow: &flow::Flow,
        local_types: &BTreeMap<&MirLocalId, &Type>,
    ) -> Result<Self, String> {
        // In the selector itself each arm writes the return place with no
        // intervening uses. A caller forwarding that selector has just one
        // opening block, which follows ordinary alias and liveness tracking.
        let mut plan = Self::default();
        let mut branches = &[][..];
        let mut rebuilt = None;
        if let Some(resolution) = cx.returned_loans.get(cx.function) {
            rebuilt = Some(&resolution.rebuilt);
            match &resolution.result {
                LoanResult::Choice { arms, .. } if arms[0].block != arms[1].block => {
                    branches = arms.as_slice();
                }
                result => {
                    plan.returned
                        .extend(result.members().iter().filter_map(|origin| origin.block));
                    // Forwarding either shape through one call keeps just
                    // that call live. Independent fields can leave several.
                    plan.returned.dedup();
                    plan.returned.extend_from_slice(&resolution.children);
                }
            }
        }
        let escapes = |block| branches.iter().any(|arm| arm.block == Some(block));
        let carries = |local: &MirLocalId| match local_types.get(local) {
            Some(Type::Reference { .. } | Type::Borrowed { .. }) => true,
            Some(ty @ Type::Tuple { .. }) => ty.loan_fields().is_some(),
            Some(Type::Enum { name }) => cx.loan_carriers.contains_key(name.as_str()),
            _ => false,
        };
        let mut aliases = BTreeMap::new();
        for (order, &block) in flow.order.iter().enumerate() {
            let node = &mir.blocks[block];
            let T::Call {
                function: MirCallee::Direct(function),
                destination,
                ..
            } = &node.terminator
            else {
                continue;
            };
            let callee = cx.callee(function)?;
            let Some(loan) = cx.returned_loans.get(function) else {
                continue;
            };
            let local = destination
                .as_ref()
                .ok_or("missing Rust loan destination")?;
            let escaping = escapes(block);
            // The two arms may assign the same return place. Inside
            // each arm, keep ordinary alias identities for projections
            // and reborrows of its own opening.
            let alias = !escaping || local != &mir.return_place;
            if alias && aliases.insert(local, block).is_some() {
                return Err(
                    "unsupported Rust construct: multiple loans assigned to the same local".into(),
                );
            }
            let slot = cx.result_step();
            if alias && mir.unnamed_locals.contains(local) {
                let ty = scalar_type(&callee.return_type)?.to_kernel_type();
                cx.scalar_operands.insert(local.clone(), (slot, None, ty));
            }
            let bound = Loan::bind(order, slot, callee, &loan.result, || cx.result_step())?;
            plan.opened.insert(block, bound);
        }
        if plan.returned.iter().any(|&block| !plan.opens(block)) {
            return Err("unsupported Rust construct: returned loan has no live origin".into());
        }
        // Follow reference copies and reborrows by local identity. A read
        // through a reference uses the loan but a scalar read does not carry
        // it forward. Only uses and definitions are visited, never all live
        // loans at each instruction.
        let mut fields = BTreeMap::new();
        let mut uses = vec![Vec::new(); mir.blocks.len()];
        for &block in flow.order.iter().rev() {
            let node = &mir.blocks[block];
            let last = &mut uses[block];
            for (index, statement) in node.statements.iter().enumerate() {
                if let S::Assign { target, value, .. } = statement
                    && !matches!(target, E::Local { .. })
                    && stores_exclusive(cx, value, local_types)
                {
                    same_loan(&plan.opened, &aliases, &fields, target, value)?;
                }
                let target = match statement {
                    S::Assign { target, .. } => Some(target),
                    _ => None,
                };
                let uses = statement_expressions(statement)
                    .chain(target.filter(|target| !matches!(target, E::Local { .. })));
                let sources = Self::record_uses(uses, index + 1, &aliases, last);
                if let Some(E::Local { name }) = target
                    && carries(name)
                {
                    if (name == &mir.return_place && plan.returned.len() > 1)
                        || rebuilt.is_some_and(|places| places.contains(name))
                    {
                        // The resolver has traced every escaping field, including
                        // disjoint writes to the return place in match arms.
                        continue;
                    }
                    if let S::Assign { value, .. } = statement
                        && let Some(field) = loan_field(value, &fields)
                    {
                        fields.insert(name.clone(), field);
                    }
                    bind(&mut aliases, name, &sources)?;
                    // In `if let Some(x) = &v[i]` the compiler reborrows
                    // the result before testing the tag and reuses that
                    // reference inside the arm. Keep its value at the
                    // definition, just as for the original loan. The same
                    // local cannot be reassigned (checked by bind).
                    if !sources.is_empty()
                        && mir.unnamed_locals.contains(name)
                        && let S::Assign {
                            value: E::Borrow { place, value_type },
                            ..
                        } = statement
                        && !value_type.is_wide_reference()
                        && matches!(place.as_ref(), E::Deref { reference, .. }
                            if matches!(reference.as_ref(), E::Local { .. }))
                    {
                        let ty = scalar_type(value_type)?.to_kernel_type();
                        cx.scalar_operands
                            .insert(name.clone(), (cx.result_step(), None, ty));
                    }
                }
            }
            if let T::Call {
                function: MirCallee::Direct(function),
                arguments,
                ..
            } = &node.terminator
            {
                exchanges_no_loan(cx, &plan.opened, &aliases, &fields, function, arguments)?;
            }
            if let T::Call { arguments, .. } = &node.terminator
                && let Some(opened) = plan.opened.get(&block)
            {
                let end = node.statements.len() + 1;
                let direct = opened.whole().map(|bound| bound.loan);
                let detached = direct.is_some_and(ReturnedLoan::detached);
                let mut parents = BTreeSet::new();
                for ((arg, param), saved) in arguments
                    .iter()
                    .zip(&opened.callee.parameters)
                    .zip(&opened.captures)
                {
                    let sources = Self::record_uses(std::iter::once(arg), end, &aliases, last);
                    // A reference passed to the companion must remain live.
                    // A scalar argument, including an index read through a
                    // reference, has already been captured by value.
                    if (saved.is_some() || detached)
                        && matches!(
                            param.value_type,
                            Type::Reference { .. } | Type::Borrowed { .. }
                        )
                    {
                        parents.extend(sources);
                    }
                }
                if detached && parents.is_empty() {
                    return Err("unsupported Rust construct: loan without a live backing".into());
                }
                if parents.iter().any(|p| plan.opened[p].order <= opened.order) {
                    return Err(
                        "unsupported Rust construct: reference loan crosses its origin".into(),
                    );
                }
                if let Some(expected) = direct.and_then(ReturnedLoan::parent_type) {
                    let Some(&origin) = parents.first().filter(|_| parents.len() == 1) else {
                        return Err("unsupported Rust construct: ambiguous backing loan".into());
                    };
                    let parent = &plan.opened[&origin];
                    let field = arguments.first().and_then(|arg| loan_field(arg, &fields));
                    let (ty, step) = parent.backing(field)?;
                    if ty != expected {
                        return Err("unsupported Rust construct: incompatible backing loan".into());
                    }
                    plan.opened.get_mut(&block).unwrap().inherited = Some(step);
                }
                plan.opened.get_mut(&block).unwrap().parents = parents;
                // Even a result that is immediately discarded must be returned.
                if !escapes(block) {
                    last.push((block, end));
                }
                continue;
            }
            let sources = Self::record_uses(
                terminator_expressions(&node.terminator),
                node.statements.len() + 1,
                &aliases,
                last,
            );
            if let T::Call {
                destination: Some(local),
                ..
            } = &node.terminator
                && carries(local)
            {
                bind(&mut aliases, local, &sources)?;
            }
        }
        if !plan.opened.is_empty() {
            if !branches.is_empty() {
                // A branch-local opening already escapes through every
                // normal exit of that arm. It has no local expiry.
                for block in &mut uses {
                    block.retain(|&(origin, _)| !escapes(origin));
                }
            }
            plan.place_endings(mir, flow, &uses)?;
        }
        Ok(plan)
    }

    /// Only the first live use needs to activate the loan's parents. In
    /// particular, N nested reborrows mark N loans, not N chains of ancestors.
    fn activate(&self, live: &mut imbl::OrdSet<(usize, usize)>, origin: usize) -> Vec<usize> {
        // Minimum postorder identifies the youngest live origin at a
        // loop header without scanning enclosing loans.
        let key = |block| (self.opened[&block].order, block);
        if live.contains(&key(origin)) {
            return Vec::new();
        }
        live.insert(key(origin));
        let mut added = vec![origin];
        let mut next = 0;
        while let Some(&child) = added.get(next) {
            crate::instrumentation::record_deterministic_work(1);
            for &parent in &self.opened[&child].parents {
                crate::instrumentation::record_deterministic_work(1);
                if !live.contains(&key(parent)) {
                    live.insert(key(parent));
                    added.push(parent);
                }
            }
            next += 1;
        }
        added
    }

    /// A loan is live on entry if it has a use here or on some successor,
    /// unless this block opens it. Persistent sets let straight paths share
    /// the whole continuation and branch merges visit only changed subtrees.
    /// End a loan at its last instruction, or just inside an arm that no
    /// longer needs it. A condition must be evaluated before those endings.
    fn place_endings(
        &mut self,
        mir: &MirBody,
        flow: &flow::Flow,
        uses: &[Vec<(usize, usize)>],
    ) -> Result<(), String> {
        use imbl::{OrdSet, ordset::DiffItem};
        let mut entry = vec![OrdSet::new(); mir.blocks.len()];
        // First compute the live-ins along the acyclic paths. A backedge
        // can keep a loan from before the loop, never one created inside.
        // Reuse the persistent header sets once to place exact expiries.
        let passes = if flow.loops.is_empty() { 1 } else { 2 };
        for pass in 0..passes {
            for (order, &block) in flow.order.iter().enumerate() {
                let node = &mir.blocks[block];
                let mut targets = node.terminator.successors(None);
                targets.sort_unstable();
                targets.dedup();
                let mut live = OrdSet::new();
                // A returned pointer remains live *through* the exit. Its
                // caller will run the companion at the last use there.
                if matches!(node.terminator, T::Return) {
                    for &origin in &self.returned {
                        self.activate(&mut live, origin);
                    }
                }
                if let Some((&first, others)) = targets.split_first() {
                    live = entry[first].clone();
                    for &target in others {
                        for change in entry[first].diff(&entry[target]) {
                            crate::instrumentation::record_deterministic_work(1);
                            if let DiffItem::Add(&origin) = change {
                                live.insert(origin);
                            }
                        }
                    }
                }
                let mut last = uses[block].iter().rev().copied().peekable();
                if matches!(node.terminator, T::If { .. } | T::Switch { .. }) {
                    // A use by the test itself must stay live up to every edge.
                    while let Some((origin, _)) =
                        last.next_if(|&(_, statement)| statement > node.statements.len())
                    {
                        self.activate(&mut live, origin);
                    }
                    for target in targets {
                        for change in entry[target].diff(&live) {
                            crate::instrumentation::record_deterministic_work(1);
                            if let DiffItem::Add(&(_, origin)) = change {
                                self.edges.entry((block, target)).or_default().push(origin);
                            }
                        }
                    }
                }
                // Later uses of a parent can keep it live beyond its child.
                for (origin, statement) in last {
                    let added = self.activate(&mut live, origin);
                    if !added.is_empty() {
                        self.ending
                            .entry(MirPoint { block, statement })
                            .or_default()
                            .extend(added);
                    }
                }
                if self.opens(block) {
                    live.remove(&(self.opened[&block].order, block));
                }
                if let Some(region) = flow.loops.get(&block) {
                    let invalid = if pass == 0 {
                        live.get_min()
                            .is_some_and(|&(first, _)| !region.header_calls || first <= order)
                    } else {
                        entry[block].diff(&live).next().is_some()
                    };
                    if invalid {
                        return Err("unsupported Rust construct: reference loan crosses a loop or its origin".into());
                    }
                }
                entry[block] = live;
            }
            if pass + 1 < passes {
                self.edges.clear();
                self.ending.clear();
            }
        }
        for ends in self.ending.values_mut().chain(self.edges.values_mut()) {
            ends.sort_unstable_by_key(|loan| self.opened[loan].order);
        }
        if !entry[0].is_empty() {
            return Err(
                "unsupported Rust construct: reference loan crosses a loop or its origin".into(),
            );
        }
        Ok(())
    }

    pub(super) fn enter(
        &self,
        from: usize,
        target: usize,
        site: Option<u32>,
        body: Sited,
    ) -> Sited {
        match self.edges.get(&(from, target)) {
            Some(origins) => Sited::at(site, self.finish(origins)).then(body),
            None => body,
        }
    }

    fn record_uses<'expr>(
        expressions: impl Iterator<Item = &'expr E>,
        statement: usize,
        aliases: &BTreeMap<&MirLocalId, usize>,
        last: &mut Vec<(usize, usize)>,
    ) -> BTreeSet<usize> {
        let mut sources = BTreeSet::new();
        let mut pending = expressions.collect::<Vec<_>>();
        while let Some(expr) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            if let E::Local { name } = expr
                && let Some(&loan) = aliases.get(name)
                && sources.insert(loan)
            {
                last.push((loan, statement));
            }
            pending.extend(expression_children(expr));
        }
        sources
    }

    pub(super) fn opens(&self, block: usize) -> bool {
        self.opened.contains_key(&block)
    }

    pub(super) fn begin(
        &self,
        cx: &mut Context<'_>,
        block: usize,
        arguments: &[E],
        destination: &MirLocalId,
    ) -> Result<ProgramStatement, String> {
        let loan = &self.opened[&block];
        let callee = loan.callee;
        let function = callee.name.as_str();
        let backed = loan
            .whole()
            .is_some_and(|bound| matches!(bound.loan.backing, LoanBacking::Inherited(_)));
        let (mut prefix, values) = if backed {
            cx.typed_arguments(
                callee.parameters[..callee.parameters.len() - 1]
                    .iter()
                    .map(|p| &p.value_type),
                arguments,
            )?
        } else {
            cx.prepared_arguments(callee, arguments)?
        };
        let mut inputs = Vec::new();
        for ((value, parameter), &step) in values
            .into_iter()
            .zip(&callee.parameters)
            .zip(&loan.captures)
        {
            let Some(step) = step else {
                inputs.push(value);
                continue;
            };
            let (capture, saved) = cx.capture_operand_at(step, value, &parameter.value_type)?;
            prefix = program_seq(prefix, capture);
            inputs.push(observe_operand(saved));
        }
        if backed {
            inputs.push(observe_operand(operand(
                loan.inherited.ok_or("missing Rust backing input")?,
            )));
        }
        // Use the observer's existing proof interface once at call entry,
        // while the views are available. Expiry reads only the saved scalar.
        let mut last_receiver = None;
        for (&(receiver, observer), &step) in &loan.observations {
            let ty = &callee.parameters[receiver].value_type;
            let function = observer.instance(ty).ok_or("missing Rust loan observer")?;
            if loan.captures[receiver].is_none() && last_receiver != Some(receiver) {
                let (capture, saved) = cx.capture_operand(inputs[receiver].clone(), ty)?;
                prefix = program_seq(prefix, capture);
                inputs[receiver] = saved;
            }
            last_receiver = Some(receiver);
            let shared = reference_view(
                observe_operand(inputs[receiver].clone()),
                scalar_type(ty)?.to_kernel_type(),
                false,
                true,
            );
            let (call, result) = cx.call_value(function, vec![shared]);
            let (capture, _) = cx.capture_operand_at(step, result, &Type::Usize)?;
            prefix = program_seq(prefix, program_seq(call, capture));
        }
        for &(receiver, step) in &loan.snapshots {
            let Type::Reference {
                mutable: true,
                pointee: ty,
            } = &callee.parameters[receiver].value_type
            else {
                return Err("missing mutable Rust loan receiver".into());
            };
            let value = crate::kernel::program_expression::typed_load(
                inputs[receiver].clone(),
                scalar_type(ty)?.to_kernel_type(),
            );
            let (capture, _) = cx.capture_operand_at(step, value, ty)?;
            prefix = program_seq(prefix, capture);
        }
        // An intermediate handle that is absent from the returned value
        // can be described at entry, before the opening moves the owner.
        // Describing it grants no rights to any of the elements.
        for bound in loan.result.members() {
            let Some(step) = bound.descriptor else {
                continue;
            };
            let group = bound
                .loan
                .projection
                .product()
                .ok_or("missing Rust loan product")?;
            let function = group
                .snapshot
                .as_ref()
                .ok_or("missing Rust loan descriptor")?;
            let receiver = bound.loan.receiver;
            let ty = &callee.parameters[receiver].value_type;
            let shared = reference_view(
                observe_operand(inputs[receiver].clone()),
                scalar_type(ty)?.to_kernel_type(),
                false,
                true,
            );
            let mut args = vec![shared];
            for argument in &bound.loan.arguments {
                args.push(expiry_input(argument, &mut |index, observer| {
                    let step = match observer {
                        Some(observer) => loan.observations[&(index, observer)],
                        None => loan.captures[index].expect("captured descriptor input"),
                    };
                    observe_operand(operand(step))
                })?);
            }
            let (call, result) = cx.call_value(function.clone(), args);
            let (capture, _) = cx.capture_operand_at(step, result, &group.handles)?;
            prefix = program_seq(prefix, program_seq(call, capture));
        }
        // A range expiry never needs the returned handle. Store it as
        // an ordinary call result, including an address-taken cursor.
        if !cx.scalar_operands.contains_key(destination)
            && loan
                .result
                .members()
                .iter()
                .all(|bound| bound.slot.is_none())
        {
            return Ok(program_seq(
                prefix,
                cx.call_then_assign(destination, function, inputs)?,
            ));
        }
        let (call, result) = cx.call_value(function, inputs);
        let (capture, saved) = cx.capture_operand_at(loan.slot, result, &callee.return_type)?;
        let open = program_seq(prefix, program_seq(call, capture));
        // Close only the permissions outside the exported path. The
        // caller receives the leaf, with the original vector's expiry.
        let open = if let Some(retire) = cx
            .returned_loans
            .get(cx.function)
            .and_then(|r| r.retired.get(&block))
        {
            let split = loan.whole().ok_or("missing Rust split origin")?;
            use returned_loans::Retire;
            let field = |index| ProgramExpression::EnumField {
                value: Box::new(observe_operand(saved.clone())),
                variant: crate::program_types::tuples::type_name(2),
                index,
            };
            match retire {
                Retire::Root(name, index) => {
                    let mut args = split.inputs.clone();
                    if !self.returned.contains(&block) {
                        // A descendant still needs the captured vector pointer.
                        args[0] = observe_operand(args[0].clone());
                    }
                    args.push(field(*index));
                    program_seq(open, program_call(name, args))
                }
                Retire::Mutable(name, index) => {
                    let receiver = match loan.inherited {
                        Some(step) => operand(step),
                        None => split
                            .inputs
                            .first()
                            .cloned()
                            .ok_or("missing split backing")?,
                    };
                    program_seq(
                        open,
                        program_call(name, vec![observe_operand(receiver), field(*index)]),
                    )
                }
                Retire::Shared(name, index) => {
                    let mut open = open;
                    if let Some(index) = index {
                        open = program_seq(open, program_call(name, vec![field(*index)]));
                    }
                    // Unlike a mutable split, a shared split only views
                    // its input. Release that view as well as the sibling.
                    program_seq(open, program_call(name, vec![split.inputs[0].clone()]))
                }
            }
        } else {
            open
        };
        if cx.scalar_operands.contains_key(destination) {
            Ok(open)
        } else {
            Ok(program_seq(
                open,
                program_assign(cx.binding(destination)?, observe_operand(saved)),
            ))
        }
    }

    pub(super) fn end(&self, block: usize, statement: usize) -> Option<ProgramStatement> {
        self.ending
            .get(&MirPoint { block, statement })
            .map(|origins| self.finish(origins))
    }

    fn finish(&self, origins: &[usize]) -> ProgramStatement {
        origins
            .iter()
            .map(|origin| self.opened[origin].finish())
            .reduce(program_seq)
            .expect("at least one loan ends here")
    }
}

/// Whether a value of type `ty` can hold a mutable loan. Shared loans may be
/// exchanged: Rust freezes every backing until the last of them ends.
fn holds_exclusive(cx: &Context<'_>, ty: &Type) -> bool {
    match ty {
        Type::Reference { mutable, .. } => *mutable,
        Type::Borrowed { constructor, .. } => {
            crate::languages::rust::standard_library::handle(constructor).is_none_or(|h| h.mutable)
        }
        Type::Tuple { components } => components.iter().any(|ty| holds_exclusive(cx, ty)),
        Type::Enum { name } => cx
            .loan_carriers
            .get(name.as_str())
            .copied()
            .unwrap_or(false),
        _ => false,
    }
}

/// Whether `ty` lets its receiver replace a loan the caller holds. An enum
/// can carry the reference to the holder.
fn lends_holder(cx: &Context<'_>, ty: &Type) -> bool {
    match ty {
        Type::Reference { pointee, .. } => holds_exclusive(cx, pointee),
        _ => matches!(ty, Type::Enum { .. }),
    }
}

/// Refuse a call that could put one argument's loan behind another. A body
/// refuses the stores it makes through loans its own types show, but a generic
/// body is analyzed once and shows none in its `T`. There a loan can only
/// reach a value whose type also names that `T`: no supported bound relates
/// two type parameters.
fn exchanges_no_loan(
    cx: &Context<'_>,
    opened: &BTreeMap<usize, Loan<'_>>,
    aliases: &BTreeMap<&MirLocalId, usize>,
    fields: &BTreeMap<MirLocalId, usize>,
    function: &str,
    arguments: &[E],
) -> Result<(), String> {
    let callee = cx.callee(function)?;
    let body = match callee.instance_of.as_deref() {
        Some(generic) => cx.callee(generic)?,
        None => callee,
    };
    let typed = arguments.iter().zip(&callee.parameters);
    for (i, (lent, given)) in typed.clone().enumerate() {
        if !holds_exclusive(cx, &given.value_type) || !lends_holder(cx, &given.value_type) {
            continue;
        }
        let mut hidden = Vec::new();
        hidden_loans(
            cx,
            &body.parameters[i].value_type,
            &given.value_type,
            &mut hidden,
        );
        for (j, (other, given)) in typed.clone().enumerate() {
            let reaches = if body.mir.is_some() {
                let written = &body.parameters[j].value_type;
                hidden.iter().any(|name| mentions(written, name))
            } else {
                holds_exclusive(cx, &given.value_type)
            };
            if i != j && reaches {
                same_loan(opened, aliases, fields, lent, other)?;
            }
        }
    }
    Ok(())
}

/// The type parameters of `written` that stand for a mutable loan in its
/// instance `given`. The empty name, which every generic type mentions, is a
/// loan behind a type that keeps no parameter name.
fn hidden_loans<'a>(cx: &Context<'_>, written: &'a Type, given: &Type, names: &mut Vec<&'a str>) {
    match (written, given) {
        (Type::Reference { pointee: a, .. }, Type::Reference { pointee: b, .. })
        | (Type::Box { pointee: a }, Type::Box { pointee: b })
        | (Type::Slice { element: a }, Type::Slice { element: b })
        | (Type::Collection { element: a, .. }, Type::Collection { element: b, .. })
        | (Type::Borrowed { element: a, .. }, Type::Borrowed { element: b, .. }) => {
            hidden_loans(cx, a, b, names);
        }
        (Type::Tuple { components: a }, Type::Tuple { components: b }) => {
            for (a, b) in a.iter().zip(b) {
                hidden_loans(cx, a, b, names);
            }
        }
        _ if !holds_exclusive(cx, given) || holds_exclusive(cx, written) => {}
        (Type::Parameter { name }, _) => names.push(name),
        _ => names.push(""),
    }
}

/// Whether `ty` can hold a value of the type parameter `name`. An enum's or
/// record's name spells its type arguments, so a match in it may be
/// accidental, which only refuses more.
fn mentions(ty: &Type, name: &str) -> bool {
    match ty {
        Type::Parameter { name: own } | Type::Enum { name: own } | Type::Record { name: own } => {
            own.contains(name)
        }
        Type::Reference { pointee: inner, .. }
        | Type::Box { pointee: inner }
        | Type::Slice { element: inner }
        | Type::Collection { element: inner, .. }
        | Type::Borrowed { element: inner, .. } => mentions(inner, name),
        Type::Tuple { components } => components.iter().any(|ty| mentions(ty, name)),
        Type::TraitObject => true,
        _ => false,
    }
}

/// Whether storing `value` can put a mutable loan at its target.
fn stores_exclusive(cx: &Context<'_>, value: &E, locals: &BTreeMap<&MirLocalId, &Type>) -> bool {
    match value {
        E::Local { name } => locals.get(name).is_none_or(|ty| holds_exclusive(cx, ty)),
        E::Borrow { value_type, .. } | E::Deref { value_type, .. } | E::Cast { value_type, .. } => {
            holds_exclusive(cx, value_type)
        }
        E::EnumConstruct { fields, .. } | E::TupleConstruct { fields, .. } => fields
            .iter()
            .any(|field| stores_exclusive(cx, field, locals)),
        E::EnumField { base, .. } => stores_exclusive(cx, base, locals),
        E::TupleField {
            components, index, ..
        } => holds_exclusive(cx, &components[*index]),
        E::Field { record, field, .. } => cx
            .records
            .get(record.as_str())
            .and_then(|record| record.fields.iter().find(|place| place.name == *field))
            .is_none_or(|place| holds_exclusive(cx, &place.value_type)),
        E::CallResult {
            function: MirCallee::Direct(function),
            ..
        } => cx
            .callee(function)
            .is_ok_and(|callee| holds_exclusive(cx, &callee.return_type)),
        _ => false,
    }
}

/// The local that held a loan names it afterwards too, so what is put behind
/// a reference to that local must hold the same one. Two values with no loan
/// opened here may come from different callers' loans.
/// Borrowed fields share the call lifetime but can borrow distinct vectors.
fn same_loan(
    opened: &BTreeMap<usize, Loan<'_>>,
    aliases: &BTreeMap<&MirLocalId, usize>,
    fields: &BTreeMap<MirLocalId, usize>,
    held: &E,
    value: &E,
) -> Result<(), String> {
    let field = |expr: &E| match expr {
        E::Deref { reference, .. } => loan_field(reference, fields),
        _ => loan_field(expr, fields),
    };
    let same_vector = |loan| {
        !matches!(opened[loan].result, LoanResult::Fields(_))
            || field(held).is_some_and(|of| field(value) == Some(of))
    };
    let loans = |expr| Loans::record_uses(std::iter::once(expr), 0, aliases, &mut Vec::new());
    let origins = loans(held);
    if origins.len() == 1 && origins == loans(value) && origins.iter().all(same_vector) {
        return Ok(());
    }
    Err(AMBIGUOUS.into())
}

const AMBIGUOUS: &str = "unsupported Rust construct: ambiguous loan through a reference assignment";

fn bind<'a>(
    aliases: &mut BTreeMap<&'a MirLocalId, usize>,
    local: &'a MirLocalId,
    sources: &BTreeSet<usize>,
) -> Result<(), String> {
    if sources.len() > 1 || aliases.contains_key(local) {
        return Err(AMBIGUOUS.into());
    }
    if let Some(&loan) = sources.first() {
        aliases.insert(local, loan);
    }
    Ok(())
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod scaling_tests {
    include!("../../../../scaling_tests/languages/rust/lowering/moves/loans.rs");
}
