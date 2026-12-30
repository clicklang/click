//! Destruction through an abstract type. The generic proof pays for
//! ownership at each abstract drop. An instance whose drop runs user code
//! also owes the consuming method's value preconditions. Find those entry
//! values in the typed body, independently of names or proof facts.

use super::*;
use crate::instrumentation::record_deterministic_work as work;

pub(super) struct Instantiation {
    pub types: Vec<Option<Type>>,
    /// Type parameter positions whose actual arguments need checked glue.
    pub checked: BTreeSet<usize>,
}

pub(super) struct Request {
    callee: a::FunDeclId,
    site: a::Span,
    enclosing: a::Span,
    checked: BTreeSet<usize>,
    arguments: Vec<a::Ty>,
    scope: ParameterScope,
}

impl Instantiation {
    pub(super) fn request(
        self,
        caller: &BodyAdapter<'_, '_>,
        name: &str,
        callee: a::FunDeclId,
        call: &a::Call,
        site: a::Span,
    ) {
        if self.checked.is_empty() {
            return;
        }
        caller
            .adapter
            .drop_requests
            .borrow_mut()
            .entry(name.into())
            .or_insert_with(|| Request {
                callee,
                site,
                enclosing: caller.body.span,
                checked: self.checked,
                arguments: call.args.iter().map(|arg| arg.ty().clone()).collect(),
                scope: std::rc::Rc::clone(&caller.adapter.callable_parameters.borrow()),
            });
    }
}

/// A summary is in declaration coordinates. A value parameter is an
/// entry value, whereas a type parameter identifies a substitution. Two
/// values can have the same type and only one of them need be dropped.
#[derive(Default)]
struct Summary {
    /// Each input that may be dropped and the type slots of that value.
    dropped: BTreeMap<usize, BTreeSet<usize>>,
    returned: Option<usize>,
    /// An effect whose receiver cannot be named at entry. Only
    /// substitutions involving these type parameters are restricted.
    opaque: BTreeSet<usize>,
}

fn slots(ty: &a::Ty) -> BTreeSet<usize> {
    let mut slots = BTreeSet::new();
    ty.dyn_visit(|t: &a::Ty| {
        work(1);
        if let a::TyKind::TypeVar(a::DeBruijnVar::Bound(_, id)) = t.kind() {
            slots.insert(id.index());
        }
    });
    slots
}

struct Value {
    local: Option<usize>,
    slots: BTreeSet<usize>,
}

impl Value {
    fn place(place: &a::Place) -> Self {
        Self {
            local: place.as_local().map(|l| l.index()),
            slots: slots(&place.ty),
        }
    }

    fn operand(op: &a::Operand) -> Self {
        match op {
            a::Operand::Move(p) => Self::place(p),
            _ => Self {
                local: None,
                slots: slots(op.ty()),
            },
        }
    }
}

struct Call {
    callee: a::FunDeclId,
    types: Vec<BTreeSet<usize>>,
    arguments: Vec<Value>,
    result: Option<usize>,
}

/// Only unique, whole moves preserve an entry value. Any other write,
/// projection or address taken invalidates that path. This is deliberately
/// independent of control flow: a conditional drop may require its guard
/// on every call, but never on the wrong value.
#[derive(Default)]
struct Body {
    parameters: usize,
    moves: BTreeMap<usize, Option<usize>>,
    drops: Vec<Value>,
    opaque: BTreeSet<usize>,
    calls: Vec<Call>,
}

impl Body {
    fn define(&mut self, local: usize, source: Option<usize>) {
        self.moves
            .entry(local)
            .and_modify(|link| *link = None)
            .or_insert(if (1..=self.parameters).contains(&local) {
                None
            } else {
                source
            });
    }

    fn invalidate(&mut self, place: &a::Place) {
        if let Some(local) = place.local_id() {
            self.define(local.index(), None);
        }
    }

    /// Compress the chain, including failed lookups and cycles. Local 0
    /// is the return place, followed by the parameters in signature order.
    fn origin(&mut self, mut local: usize) -> Option<usize> {
        let mut path = Vec::new();
        while let Some(link) = self.moves.get_mut(&local) {
            work(1);
            let source = link.take()?;
            path.push(local);
            local = source;
        }
        if !(1..=self.parameters).contains(&local) {
            return None;
        }
        for through in path {
            self.moves.insert(through, Some(local));
        }
        Some(local - 1)
    }

    fn statement(&mut self, statement: &u::StatementKind) {
        match statement {
            u::StatementKind::Assign(place, value) => {
                if let a::Rvalue::Ref { place, .. } | a::Rvalue::RawPtr { place, .. } = value {
                    self.invalidate(place);
                }
                if let Some(local) = place.as_local() {
                    let source = match value {
                        a::Rvalue::Use(a::Operand::Move(p), _) => p.as_local().map(|l| l.index()),
                        _ => None,
                    };
                    self.define(local.index(), source);
                } else {
                    self.invalidate(place);
                }
            }
            u::StatementKind::SetDiscriminant(place, _) => self.invalidate(place),
            _ => {}
        }
    }

    fn call(&mut self, adapter: &Adapter<'_>, call: &a::Call, lowered: &T) {
        // The adapter has already checked the identity and signature of
        // the explicit drop and any modeled library operation.
        if matches!(lowered, T::DropValue { .. })
            && let [value] = call.args.as_slice()
        {
            self.drops.push(Value::operand(value));
            self.invalidate(&call.dest);
            return;
        }
        if let a::FnOperand::Regular(ptr) = &call.func {
            if let T::Call {
                function: MirCallee::Direct(name),
                ..
            } = lowered
            {
                if adapter
                    .core_methods
                    .borrow()
                    .get(name)
                    .is_some_and(super::super::standard_library::no_drop)
                {
                    self.invalidate(&call.dest);
                    return;
                }
                if let a::FnPtrKind::Fun(callee) = *ptr.kind
                    && adapter.functions.contains_key(&callee)
                    && call.args.len() == adapter.krate.fun_decls[callee].signature.inputs.len()
                {
                    // A return into a field changes the enclosing value.
                    // Only a whole destination can forward an input.
                    let result = call.dest.as_local().map(|l| l.index());
                    if result.is_none() {
                        self.invalidate(&call.dest);
                    }
                    self.calls.push(Call {
                        callee,
                        types: ptr.generics.types.iter().map(slots).collect(),
                        arguments: call.args.iter().map(Value::operand).collect(),
                        result,
                    });
                    return;
                }
            }
            self.opaque
                .extend(ptr.generics.types.iter().flat_map(slots));
        }
        self.opaque
            .extend(call.args.iter().flat_map(|arg| slots(arg.ty())));
        self.invalidate(&call.dest);
    }

    fn summarize(mut self, summaries: &BTreeMap<a::FunDeclId, Summary>) -> Summary {
        for call in std::mem::take(&mut self.calls) {
            work(1 + call.arguments.len() + call.types.len());
            let callee = summaries.get(&call.callee);
            if let Some(result) = call.result {
                let source = callee
                    .and_then(|summary| summary.returned)
                    .and_then(|i| call.arguments.get(i)?.local);
                self.define(result, source);
            }
            // A recursion edge or a declaration without a checked body
            // supplies no guarantee about its type arguments.
            let Some(callee) = callee else {
                self.opaque.extend(call.types.into_iter().flatten());
                self.opaque
                    .extend(call.arguments.into_iter().flat_map(|value| value.slots));
                continue;
            };
            for (i, slots) in call.types.into_iter().enumerate() {
                if callee.opaque.contains(&i) {
                    self.opaque.extend(slots);
                }
            }
            for (i, arg) in call.arguments.into_iter().enumerate() {
                if callee.dropped.contains_key(&i) {
                    self.drops.push(arg);
                }
            }
        }
        let mut dropped = BTreeMap::<usize, BTreeSet<usize>>::new();
        for value in std::mem::take(&mut self.drops) {
            work(1);
            if value.slots.is_empty() {
                continue;
            }
            if let Some(input) = value.local.and_then(|local| self.origin(local)) {
                dropped.entry(input).or_default().extend(value.slots);
            } else {
                self.opaque.extend(value.slots);
            }
        }
        Summary {
            dropped,
            returned: self.origin(0),
            opaque: self.opaque,
        }
    }
}

#[derive(Default)]
pub(super) struct Index {
    bodies: BTreeMap<a::FunDeclId, Body>,
    summaries: BTreeMap<a::FunDeclId, Summary>,
}

impl Index {
    /// Read the source places while block numbers still correspond to
    /// the selected MIR. Library identities come from the adapted calls.
    pub(super) fn record(
        &mut self,
        adapter: &Adapter<'_>,
        id: a::FunDeclId,
        source: &u::ExprBody,
        blocks: &[out::MirBlock],
    ) {
        let mut body = Body {
            parameters: source.locals.arg_count,
            ..Body::default()
        };
        for (block, lowered) in source.body.iter().zip(blocks) {
            work(1 + block.statements.len());
            for statement in &block.statements {
                body.statement(&statement.kind);
            }
            match &block.terminator.kind {
                u::TerminatorKind::Drop { place, .. } => body.drops.push(Value::place(place)),
                u::TerminatorKind::Call { call, .. } => {
                    body.call(adapter, call, &lowered.terminator)
                }
                _ => {}
            }
        }
        self.bodies.insert(id, body);
    }

    /// Finish callees before their callers. A body on this stack has
    /// left the index but has no summary yet, so a back edge is opaque.
    fn summary(&mut self, root: a::FunDeclId) -> Option<&Summary> {
        let mut pending = vec![(root, None::<Body>)];
        while let Some((id, finishing)) = pending.pop() {
            work(1);
            if let Some(body) = finishing {
                self.summaries.insert(id, body.summarize(&self.summaries));
            } else if let Some(body) = self.bodies.remove(&id) {
                let callees = body
                    .calls
                    .iter()
                    .map(|call| (call.callee, None))
                    .collect::<Vec<_>>();
                pending.push((id, Some(body)));
                pending.extend(callees);
            }
        }
        self.summaries.get(&root)
    }

    pub(super) fn instantiate(
        mut self,
        adapter: &Adapter<'_>,
        source: &str,
    ) -> Result<out::GenericDrops, String> {
        let mut drops = out::GenericDrops::new();
        for (name, request) in adapter.drop_requests.take() {
            let at_call = |reason: String| {
                format!(
                    "{} at call to `{}`: {reason}",
                    refusal_location(adapter.krate, source, request.site, request.enclosing),
                    super::super::names::display_rust_names(&name)
                )
            };
            let summary = self.summary(request.callee);
            let Some(summary) = summary.filter(|s| s.opaque.is_disjoint(&request.checked)) else {
                return Err(at_call(unsupported(
                    "generic destructor effect without a checked whole input",
                )));
            };
            let mut inputs = BTreeMap::new();
            adapter
                .with_callable_parameters(request.scope, || {
                    for (&index, slots) in &summary.dropped {
                        work(1);
                        if slots.is_disjoint(&request.checked) {
                            continue;
                        }
                        let argument = request
                            .arguments
                            .get(index)
                            .ok_or_else(|| unsupported("missing generic destructor argument"))?;
                        let owner = adapter
                            .composable_type(argument)?
                            .resource_type_name()
                            .ok_or_else(|| unsupported("generic destructor receiver type"))?;
                        adapter.register_cleanup(argument)?;
                        inputs.insert(index, owner);
                    }
                    Ok::<_, String>(())
                })
                .map_err(at_call)?;
            if !inputs.is_empty() {
                drops.insert(name, inputs);
            }
        }
        Ok(drops)
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/languages/rust/charon/generic_drops.rs");
}
