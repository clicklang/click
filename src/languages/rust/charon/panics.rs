//! Rust panics, `assert!(c)`, `panic!("...")` or `unreachable!()`: a block
//! that can only reach a call of `core::panicking` is never executed, which
//! the verifier proves. Each such block becomes one `Panic` obligation named
//! by the panic's message, and the statements that build the message are
//! dropped with it: a block shown unreachable has no effect to model.
use super::*;

/// The `core::panicking` or `std::panicking` function `callee` is, when it
/// is one: a function of the standard library that never returns.
fn panicking(callee: &a::FunDecl) -> bool {
    !callee.item_meta.is_local
        && matches!(callee.signature.output.kind(), a::TyKind::Never)
        && matches!(callee.item_meta.name.name.as_slice(), [
            a::PathElem::Ident(krate, _),
            a::PathElem::Ident(module, _),
            ..
        ] if matches!(krate.as_str(), "core" | "std") && module == "panicking")
}

/// The string constant `operand` is, `"..."` or `&"..."`.
fn string(constant: &a::ConstantExpr) -> Option<&str> {
    match constant.kind() {
        a::ConstantExprKind::Str(text) => Some(text.as_str()),
        a::ConstantExprKind::Ref(inner, _) => string(inner),
        _ => None,
    }
}

fn operand_string(operand: &a::Operand) -> Option<&str> {
    match operand {
        a::Operand::Const(constant) => string(constant),
        _ => None,
    }
}

/// Whether evaluating `value` may panic: an operation with its own check,
/// or an index into an array or slice anywhere in it.
fn may_panic(value: &a::Rvalue) -> bool {
    let mut indexed = false;
    value.dyn_visit(|projection: &a::ProjectionElem| {
        indexed |= !matches!(
            projection,
            a::ProjectionElem::Deref
                | a::ProjectionElem::Field(..)
                | a::ProjectionElem::PtrMetadata
        );
    });
    indexed
        || matches!(
            value,
            a::Rvalue::BinaryOp(..) | a::Rvalue::UnaryOp(a::UnOp::Neg(_), _)
        )
}

/// A body whose panicking blocks are emptied, with each one's message.
pub(super) struct PanicBody {
    pub(super) body: u::ExprBody,
    pub(super) messages: BTreeMap<u::BlockId, String>,
    /// The locals only the emptied blocks mentioned, which the function no
    /// longer declares.
    pub(super) pruned: BTreeSet<a::LocalId>,
}

impl Adapter<'_> {
    fn panic_call<'b>(&self, block: &'b u::BlockData) -> Option<&'b a::Call> {
        let u::TerminatorKind::Call { call, .. } = &block.terminator.kind else {
            return None;
        };
        let callee = self.regular_callee(call)?;
        panicking(callee).then_some(call)
    }

    /// The local holding the message of the `Option::expect` or
    /// `Result::expect` call `block` ends with.
    fn expect_message(&self, block: &u::BlockData) -> Option<a::LocalId> {
        let u::TerminatorKind::Call { call, .. } = &block.terminator.kind else {
            return None;
        };
        let callee = self.regular_callee(call)?;
        // `Result::expect` has no diagnostic item; it is the inherent method
        // of `core::result`'s `impl<T, E> Result<T, E>`.
        let result_expect = matches!(callee.item_meta.name.name.as_slice(), [
            a::PathElem::Ident(core, _),
            a::PathElem::Ident(result, _),
            a::PathElem::Impl(a::ImplElem::Ty(_)),
            a::PathElem::Ident(method, d),
        ] if core == "core" && result == "result" && method == "expect"
            && *d == a::Disambiguator::ZERO
            && matches!(callee.src, a::FunSource::Normal));
        if callee.item_meta.is_local
            || (callee.item_meta.diagnostic_item.as_deref() != Some("option_expect")
                && !result_expect)
        {
            return None;
        }
        match call.args.as_slice() {
            [_, a::Operand::Move(message) | a::Operand::Copy(message)] => message.as_local(),
            _ => None,
        }
    }

    /// `body` with each block that can only reach a panic emptied and each
    /// `expect` message unbuilt, or `None` when neither occurs or a message
    /// cannot be dropped.
    pub(super) fn panic_body(&self, body: &u::ExprBody) -> Option<PanicBody> {
        let blocks = &body.body;
        let mut panics: BTreeSet<u::BlockId> = blocks
            .iter_enumerated()
            .filter(|(_, block)| self.panic_call(block).is_some())
            .map(|(id, _)| id)
            .collect();
        // `o.expect("...")`'s message serves its panic alone: the statements
        // that build it are dropped with the panic. They also run when the
        // call returns, so none may panic itself, as `["a", "b"][i]` does.
        let mut messages_built: BTreeMap<u::BlockId, BTreeSet<usize>> = BTreeMap::new();
        let mut message_locals = BTreeSet::new();
        for (id, block) in blocks.iter_enumerated() {
            let Some(message) = self.expect_message(block) else {
                continue;
            };
            let mut locals = BTreeSet::from([message]);
            let mut built = BTreeSet::new();
            for (index, statement) in block.statements.iter().enumerate().rev() {
                if let u::StatementKind::Assign(place, value) = &statement.kind
                    && place
                        .as_local()
                        .is_some_and(|local| locals.contains(&local))
                {
                    if may_panic(value) {
                        return None;
                    }
                    built.insert(index);
                    value.dyn_visit(|local: &a::LocalId| {
                        locals.insert(*local);
                    });
                }
            }
            message_locals.extend(locals);
            messages_built.insert(id, built);
        }
        if panics.is_empty() && messages_built.is_empty() {
            return None;
        }
        // A block panics when every way it continues, other than unwinding,
        // panics.
        loop {
            let before = panics.len();
            for (id, block) in blocks.iter_enumerated() {
                if panics.contains(&id) {
                    continue;
                }
                let successors: Vec<u::BlockId> = match &block.terminator.kind {
                    u::TerminatorKind::Goto { target }
                    | u::TerminatorKind::Call { target, .. }
                    | u::TerminatorKind::Drop { target, .. }
                    | u::TerminatorKind::Assert { target, .. } => vec![*target],
                    u::TerminatorKind::Switch { branches, .. } => {
                        branches.iter().copied().collect()
                    }
                    _ => Vec::new(),
                };
                if !successors.is_empty() && successors.iter().all(|s| panics.contains(s)) {
                    panics.insert(id);
                }
            }
            if panics.len() == before {
                break;
            }
        }
        let messages = panics
            .iter()
            .map(|id| (*id, self.panic_message(body, &panics, *id)))
            .collect();
        let mentioned =
            |id: u::BlockId, block: &u::BlockData, locals: &mut BTreeSet<a::LocalId>| {
                let built = messages_built.get(&id);
                for (index, statement) in block.statements.iter().enumerate() {
                    if !matches!(
                        statement.kind,
                        u::StatementKind::StorageLive(_) | u::StatementKind::StorageDead(_)
                    ) && !built.is_some_and(|built| built.contains(&index))
                    {
                        statement.dyn_visit(|local: &a::LocalId| {
                            locals.insert(*local);
                        });
                    }
                }
                match &block.terminator.kind {
                    // The message argument of `expect` is not passed on.
                    u::TerminatorKind::Call { call, .. } if built.is_some() => {
                        call.dest.dyn_visit(|local: &a::LocalId| {
                            locals.insert(*local);
                        });
                        call.args[0].dyn_visit(|local: &a::LocalId| {
                            locals.insert(*local);
                        });
                    }
                    _ => block.terminator.dyn_visit(|local: &a::LocalId| {
                        locals.insert(*local);
                    }),
                }
            };
        let mut inside = message_locals.clone();
        let mut outside = BTreeSet::new();
        for (id, block) in blocks.iter_enumerated() {
            if panics.contains(&id) {
                mentioned(id, block, &mut inside);
            } else {
                mentioned(id, block, &mut outside);
            }
        }
        // A message another statement reads is kept, and refused there.
        if !message_locals.is_disjoint(&outside) {
            return None;
        }
        let parameters = body.locals.arg_count;
        let pruned: BTreeSet<a::LocalId> = inside
            .difference(&outside)
            .filter(|local| local.index() > parameters)
            .copied()
            .collect();
        let mut rewritten = body.clone();
        for (id, block) in rewritten.body.iter_mut_enumerated() {
            if panics.contains(&id) {
                block.statements.clear();
                block.terminator.kind = u::TerminatorKind::UndefinedBehavior;
            } else {
                if let Some(built) = messages_built.get(&id) {
                    let mut index = 0;
                    block.statements.retain(|_| {
                        index += 1;
                        !built.contains(&(index - 1))
                    });
                }
                block.statements.retain(|statement| {
                    !matches!(statement.kind,
                        u::StatementKind::StorageLive(local) | u::StatementKind::StorageDead(local)
                            if pruned.contains(&local))
                });
            }
        }
        let mut pruned = pruned;
        unpair_borrows(&mut rewritten, &mut pruned);
        Some(PanicBody {
            body: rewritten,
            messages,
            pruned,
        })
    }

    /// `assert_eq!`'s and `assert_ne!`'s message, as Rust prints it without
    /// its quotes, `assertion left == right failed`, when
    /// `call` is their `core::panicking::assert_failed`.
    fn assert_failed_message(
        &self,
        body: &u::ExprBody,
        panics: &BTreeSet<u::BlockId>,
        call: &a::Call,
    ) -> Option<String> {
        let callee = self.regular_callee(call)?;
        if !matches!(callee.item_meta.name.name.last(), Some(a::PathElem::Ident(name, _)) if name == "assert_failed")
        {
            return None;
        }
        let variant = panics.iter().find_map(|id| {
            body.body[*id].statements.iter().find_map(|statement| {
                let u::StatementKind::Assign(
                    _,
                    a::Rvalue::Aggregate(a::AggregateKind::Adt(r, Some(variant), None), _),
                ) = &statement.kind
                else {
                    return None;
                };
                let decl = self.krate.type_decls.get(r.id)?;
                protocol::path(&decl.item_meta.name, &["core", "panicking", "AssertKind"])
                    .then_some(variant.index())
            })
        })?;
        let relation = match variant {
            0 => "==",
            1 => "!=",
            _ => return None,
        };
        Some(format!("assertion left {relation} right failed"))
    }

    /// The message of the panic block `id` reaches: the string the panic
    /// function is called with, or that a constant `format_args!` holds.
    fn panic_message(
        &self,
        body: &u::ExprBody,
        panics: &BTreeSet<u::BlockId>,
        id: u::BlockId,
    ) -> String {
        let mut current = id;
        let mut seen = BTreeSet::new();
        while seen.insert(current) {
            let block = &body.body[current];
            if let Some(call) = self.panic_call(block) {
                if let Some(message) = self.assert_failed_message(body, panics, call) {
                    return message;
                }
                let argument = call.args.first();
                if let Some(text) = argument.and_then(operand_string) {
                    return text.to_string();
                }
                // `panic_fmt(Arguments::from_str("..."))`.
                if let Some(a::Operand::Move(place) | a::Operand::Copy(place)) = argument
                    && let Some(local) = place.as_local()
                    && let Some(text) = panics.iter().find_map(|other| {
                        let u::TerminatorKind::Call { call, .. } =
                            &body.body[*other].terminator.kind
                        else {
                            return None;
                        };
                        (call.dest.as_local() == Some(local))
                            .then(|| call.args.first().and_then(operand_string))
                            .flatten()
                    })
                {
                    return text.to_string();
                }
                return "formatted message".into();
            }
            match &block.terminator.kind {
                u::TerminatorKind::Goto { target }
                | u::TerminatorKind::Call { target, .. }
                | u::TerminatorKind::Drop { target, .. }
                | u::TerminatorKind::Assert { target, .. } => current = *target,
                _ => break,
            }
        }
        "panic".into()
    }
}

/// A branch whose one side panics, `if c { ... } else { panic }`, is the
/// assertion `c`: a refusal names the condition, not the unreachable block.
pub(super) fn assert_branches(blocks: &mut [out::MirBlock]) {
    for index in 0..blocks.len() {
        let T::If {
            condition,
            then_target,
            else_target,
        } = &blocks[index].terminator
        else {
            continue;
        };
        let message = |target: usize| match &blocks[target].terminator {
            T::Panic { message } if blocks[target].statements.is_empty() => Some(message.clone()),
            _ => None,
        };
        let (condition, message, target) = match (message(*then_target), message(*else_target)) {
            (None, Some(message)) => (condition.clone(), message, *then_target),
            (Some(message), None) => (
                E::Not {
                    value: Box::new(condition.clone()),
                },
                message,
                *else_target,
            ),
            _ => continue,
        };
        blocks[index]
            .statements
            .push(S::Assert { condition, message });
        blocks[index].terminator = T::Goto { target };
    }
}

/// Whether reading the shared borrow of `place` that defines `borrow`, or a
/// value built from it in `holders`, is reading `place` itself.
///
/// The borrow freezes a place inside a local. It does not freeze a reference
/// the place goes through: `p` may be assigned while `*p` is borrowed. So a
/// place through one reference is fixed only when the local holding that
/// reference, and any local indexing the place, is written once at most, or
/// not between the borrow and the holders' last mention. One through a
/// reference held in memory is not.
fn fixed_place(
    body: &u::ExprBody,
    place: &a::Place,
    borrow: a::LocalId,
    holders: &BTreeSet<a::LocalId>,
) -> bool {
    match dereferences(place) {
        0 => return true,
        1 => {}
        _ => return false,
    }
    let mut locals = BTreeSet::new();
    place.dyn_visit(|local: &a::LocalId| {
        locals.insert(*local);
    });
    // A place inside one of `locals` itself, not behind a reference it holds.
    let inside = |place: &a::Place| {
        let mut root = place;
        while let a::PlaceKind::Projection(base, _) = &root.kind {
            root = base;
        }
        root.as_local()
            .filter(|local| locals.contains(local) && dereferences(place) == 0)
    };
    let written = |statement: &u::Statement| match &statement.kind {
        u::StatementKind::Assign(target, value) => inside(target).or_else(|| match value {
            a::Rvalue::Ref { place, kind, .. } if !matches!(kind, a::BorrowKind::Shared) => {
                inside(place)
            }
            _ => None,
        }),
        _ => None,
    };
    let result = |block: &u::BlockData| match &block.terminator.kind {
        u::TerminatorKind::Call { call, .. } => inside(&call.dest),
        _ => None,
    };
    let mut writes: BTreeMap<a::LocalId, usize> = locals
        .iter()
        .map(|local| {
            let parameter = (1..=body.locals.arg_count).contains(&local.index());
            (*local, usize::from(parameter))
        })
        .collect();
    let mut start = None;
    let mut mentions = 0;
    let holds = |found: &mut usize, local: &a::LocalId| {
        *found += usize::from(holders.contains(local));
    };
    for (id, block) in body.body.iter_enumerated() {
        for (index, statement) in block.statements.iter().enumerate() {
            if let u::StatementKind::Assign(target, value) = &statement.kind {
                if target.as_local() == Some(borrow) {
                    start = Some((id, index));
                }
                if matches!(value, a::Rvalue::RawPtr { place, .. } if inside(place).is_some()) {
                    return false;
                }
            }
            if let Some(local) = written(statement) {
                *writes.get_mut(&local).unwrap() += 1;
            }
            if !storage(statement) {
                statement.dyn_visit(|local: &a::LocalId| holds(&mut mentions, local));
            }
        }
        if let Some(local) = result(block) {
            *writes.get_mut(&local).unwrap() += 1;
        }
        block
            .terminator
            .dyn_visit(|local: &a::LocalId| holds(&mut mentions, local));
    }
    if writes.values().all(|writes| *writes <= 1) {
        return true;
    }
    // Follow the one way on from the borrow until every mention is passed.
    let Some((mut id, mut first)) = start else {
        return false;
    };
    let mut seen = BTreeSet::new();
    let mut passed = 0;
    while seen.insert(id) {
        let block = &body.body[id];
        for statement in &block.statements[first..] {
            if !storage(statement) {
                statement.dyn_visit(|local: &a::LocalId| holds(&mut passed, local));
            }
            if passed == mentions {
                return true;
            }
            if written(statement).is_some() {
                return false;
            }
        }
        block
            .terminator
            .dyn_visit(|local: &a::LocalId| holds(&mut passed, local));
        if passed == mentions {
            return true;
        }
        if result(block).is_some() {
            return false;
        }
        id = match &block.terminator.kind {
            u::TerminatorKind::Goto { target }
            | u::TerminatorKind::Call { target, .. }
            | u::TerminatorKind::Drop { target, .. }
            | u::TerminatorKind::Assert { target, .. } => *target,
            _ => return false,
        };
        first = 0;
    }
    false
}

/// The locals that read a field of the pair `pair` back.
fn readers(body: &u::ExprBody, pair: a::LocalId) -> BTreeSet<a::LocalId> {
    let statements = body.body.iter().flat_map(|block| &block.statements);
    statements
        .filter_map(|statement| match &statement.kind {
            u::StatementKind::Assign(target, a::Rvalue::Use(a::Operand::Copy(place), _)) => {
                matches!(&place.kind, a::PlaceKind::Projection(base, _)
                    if base.as_local() == Some(pair))
                .then(|| target.as_local())
                .flatten()
            }
            _ => None,
        })
        .collect()
}

/// How many references `place` goes through.
fn dereferences(place: &a::Place) -> usize {
    let mut count = 0;
    let mut place = place;
    while let a::PlaceKind::Projection(base, element) = &place.kind {
        count += usize::from(matches!(element, a::ProjectionElem::Deref));
        place = base;
    }
    count
}

fn storage(statement: &u::Statement) -> bool {
    matches!(
        statement.kind,
        u::StatementKind::StorageLive(_) | u::StatementKind::StorageDead(_)
    )
}

/// `assert_eq!(x, y)` pairs its operands' borrows, `t = (&x, &y)`, and reads
/// them back, `left = copy t.0`: each read is the borrow itself, `left =
/// &x`, when that is still the same address (`fixed_place`). The pair and
/// the temporaries that held the borrows are dropped.
fn unpair_borrows(body: &mut u::ExprBody, pruned: &mut BTreeSet<a::LocalId>) {
    let mentions = |body: &u::ExprBody, wanted: a::LocalId| {
        let mut count = 0;
        for block in &body.body {
            for statement in &block.statements {
                if !matches!(
                    statement.kind,
                    u::StatementKind::StorageLive(_) | u::StatementKind::StorageDead(_)
                ) {
                    statement
                        .dyn_visit(|local: &a::LocalId| count += usize::from(*local == wanted));
                }
            }
            block
                .terminator
                .dyn_visit(|local: &a::LocalId| count += usize::from(*local == wanted));
        }
        count
    };
    let shared_borrow =
        |body: &u::ExprBody, operand: &a::Operand| -> Option<(a::LocalId, a::Rvalue)> {
            let a::Operand::Move(place) = operand else {
                return None;
            };
            let local = place.as_local()?;
            let mut definition = None;
            for block in &body.body {
                for statement in &block.statements {
                    if let u::StatementKind::Assign(target, value) = &statement.kind
                        && target.as_local() == Some(local)
                    {
                        if definition.is_some() {
                            return None;
                        }
                        definition = Some(value.clone());
                    }
                }
            }
            let definition = definition?;
            matches!(
                definition,
                a::Rvalue::Ref {
                    kind: a::BorrowKind::Shared,
                    ..
                }
            )
            .then_some((local, definition))
        };
    let mut pairs = Vec::new();
    for block in &body.body {
        for statement in &block.statements {
            let u::StatementKind::Assign(
                target,
                a::Rvalue::Aggregate(a::AggregateKind::Adt(r, None, None), fields),
            ) = &statement.kind
            else {
                continue;
            };
            let (Some(pair), [left, right]) = (target.as_local(), fields.as_slice()) else {
                continue;
            };
            if r.builtin != Some(a::BuiltinAdt::Tuple) {
                continue;
            }
            let (Some(left), Some(right)) = (shared_borrow(body, left), shared_borrow(body, right))
            else {
                continue;
            };
            // The read-back takes each borrow again, after the second operand
            // ran: `assert_eq!(*p, { p = &y; 2 })` compares the old `*p`.
            let readers = readers(body, pair);
            let fixed = |(local, borrow): &(a::LocalId, a::Rvalue)| {
                let mut holders = readers.clone();
                holders.extend([pair, *local]);
                matches!(borrow, a::Rvalue::Ref { place, .. }
                    if fixed_place(body, place, *local, &holders))
            };
            if !fixed(&left) || !fixed(&right) {
                continue;
            }
            pairs.push((pair, [left, right]));
        }
    }
    for (pair, borrows) in pairs {
        // Each borrow temporary is defined and moved into the pair, and the
        // pair is otherwise only read field by field.
        if borrows.iter().any(|(local, _)| mentions(body, *local) != 2) {
            continue;
        }
        let mut reads = 0;
        let mut defined = 0;
        for block in &body.body {
            for statement in &block.statements {
                let u::StatementKind::Assign(target, value) = &statement.kind else {
                    continue;
                };
                if target.as_local() == Some(pair) {
                    defined += 1;
                }
                if let a::Rvalue::Use(a::Operand::Copy(place), _) = value
                    && let a::PlaceKind::Projection(base, a::ProjectionElem::Field(None, field)) =
                        &place.kind
                    && base.as_local() == Some(pair)
                    && field.index() < 2
                {
                    reads += 1;
                }
            }
        }
        if defined != 1 || mentions(body, pair) != defined + reads {
            continue;
        }
        let removed = [pair, borrows[0].0, borrows[1].0];
        for block in body.body.iter_mut() {
            block.statements.retain(|statement| match &statement.kind {
                u::StatementKind::Assign(target, _) => !target
                    .as_local()
                    .is_some_and(|local| removed.contains(&local)),
                u::StatementKind::StorageLive(local) | u::StatementKind::StorageDead(local) => {
                    !removed.contains(local)
                }
                _ => true,
            });
            for statement in &mut block.statements {
                if let u::StatementKind::Assign(_, value) = &mut statement.kind
                    && let a::Rvalue::Use(a::Operand::Copy(place), _) = value
                    && let a::PlaceKind::Projection(base, a::ProjectionElem::Field(None, field)) =
                        &place.kind
                    && base.as_local() == Some(pair)
                {
                    *value = borrows[field.index()].1.clone();
                }
            }
        }
        pruned.extend(removed);
        // A read-back used only through its referent, `_9 = copy *left`,
        // reads the borrowed place itself.
        for (local, borrow) in borrows {
            let a::Rvalue::Ref {
                place: borrowed, ..
            } = borrow
            else {
                continue;
            };
            let mut readers = Vec::new();
            for block in &body.body {
                for statement in &block.statements {
                    if let u::StatementKind::Assign(target, value) = &statement.kind
                        && let Some(reader) = target.as_local()
                        && matches!(value, a::Rvalue::Ref { place, .. } if *place == borrowed)
                        && reader != local
                    {
                        readers.push(reader);
                    }
                }
            }
            for reader in readers {
                let mut through = 0;
                for block in &body.body {
                    block.dyn_visit(|place: &a::Place| {
                        if matches!(&place.kind, a::PlaceKind::Projection(base, a::ProjectionElem::Deref) if base.as_local() == Some(reader))
                        {
                            through += 1;
                        }
                    });
                }
                if mentions(body, reader) != through + 1 {
                    continue;
                }
                for block in body.body.iter_mut() {
                    block.statements.retain(|statement| match &statement.kind {
                        u::StatementKind::Assign(target, _) => target.as_local() != Some(reader),
                        u::StatementKind::StorageLive(local)
                        | u::StatementKind::StorageDead(local) => *local != reader,
                        _ => true,
                    });
                    block.dyn_visit_mut(|place: &mut a::Place| {
                        if matches!(&place.kind, a::PlaceKind::Projection(base, a::ProjectionElem::Deref) if base.as_local() == Some(reader))
                        {
                            *place = borrowed.clone();
                        }
                    });
                }
                pruned.insert(reader);
            }
        }
    }
}
