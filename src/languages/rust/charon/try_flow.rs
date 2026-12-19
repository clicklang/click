//! Common ControlFlow checks for the Option and Result rewrites of `?`.
use super::*;

#[derive(Clone, Copy, PartialEq)]
pub(super) enum TryCall {
    Branch,
    FromResidual,
}

pub(super) enum TryFamily {
    Option,
    Result,
}

pub(super) struct TryMethod<'a> {
    pub(super) kind: TryCall,
    pub(super) callee: &'a a::FunDecl,
    pub(super) imp: &'a a::TraitImpl,
}

impl Adapter<'_> {
    pub(super) fn control_flow_arguments<'t>(
        &self,
        ty: &'t a::Ty,
    ) -> Option<(&'t a::Ty, &'t a::Ty)> {
        let a::TyKind::Adt(r) = ty.kind() else {
            return None;
        };
        let decl = self.krate.type_decls.get(r.id)?;
        let [residual, output] = r.generics.types.as_raw_slice() else {
            return None;
        };
        (r.builtin.is_none()
            && !decl.item_meta.is_local
            && protocol::path(
                &decl.item_meta.name,
                &["core", "ops", "control_flow", "ControlFlow"],
            )
            && decl.item_meta.diagnostic_item.as_deref() == Some("ControlFlow"))
        .then_some((residual, output))
    }

    pub(super) fn try_method(
        &self,
        call: &a::Call,
        family: TryFamily,
    ) -> Result<Option<TryMethod<'_>>, String> {
        let a::FnOperand::Regular(ptr) = &call.func else {
            return Ok(None);
        };
        let Ok(id) = self.resolve(ptr) else {
            return Ok(None);
        };
        let Some(callee) = self.krate.fun_decls.get(id) else {
            return Ok(None);
        };
        let a::FunSource::TraitImpl {
            trait_ref,
            impl_ref,
            item_id,
            ..
        } = &callee.src
        else {
            return Ok(None);
        };
        let Some(tr) = self.krate.trait_decls.get(trait_ref.id) else {
            return Ok(None);
        };
        let kind = if protocol::path(&tr.item_meta.name, &["core", "ops", "try_trait", "Try"])
            && tr.item_meta.lang_item == Some(LangItem::Try)
        {
            TryCall::Branch
        } else if protocol::path(
            &tr.item_meta.name,
            &["core", "ops", "try_trait", "FromResidual"],
        ) {
            TryCall::FromResidual
        } else {
            return Ok(None);
        };
        let (method, implemented) = match kind {
            TryCall::Branch => ("branch", 1),
            TryCall::FromResidual => ("from_residual", 2),
        };
        let name = &callee.item_meta.name.name;

        // Leave core::result calls to the Result pass, including malformed
        // implementations whose diagnostics belong to that pass.
        let implementation = self.krate.trait_impls.get(impl_ref.id);
        let is_result = implementation.is_some_and(|imp| {
            matches!(imp.item_meta.name.name.as_slice(), [
                a::PathElem::Ident(core, _),
                a::PathElem::Ident(result, _),
                a::PathElem::Impl(_),
            ] if core == "core" && result == "result")
        });
        let (expected_module, parameters, refusal) = match family {
            TryFamily::Option if !is_result => ("option", 1, "`?` implementation identity"),
            TryFamily::Result if is_result => (
                "result",
                if kind == TryCall::Branch { 2 } else { 3 },
                "`?` on a `Result` implementation identity",
            ),
            _ => return Ok(None),
        };
        let imp = implementation.ok_or_else(|| unsupported(refusal))?;
        if tr.item_meta.is_local
            || callee.item_meta.is_local
            || callee.signature.is_unsafe
            || imp.item_meta.is_local
            || imp.is_unsafe
            || imp.is_negative
            || !matches!(imp.src, a::TraitImplSource::Normal)
            || imp.impl_trait.id != trait_ref.id
            || !matches!(name.as_slice(), [.., a::PathElem::Ident(last, d)]
                if last == method && *d == a::Disambiguator::ZERO)
            || name[..name.len() - 1] != imp.item_meta.name.name
            || !matches!(imp.item_meta.name.name.as_slice(), [
                a::PathElem::Ident(core, d0),
                a::PathElem::Ident(module, d1),
                a::PathElem::Impl(a::ImplElem::Trait(own)),
            ] if core == "core" && module == expected_module && d0.is_zero() && d1.is_zero()
                && *own == impl_ref.id)
            || imp
                .methods
                .get(*item_id)
                .is_none_or(|m| m.skip_binder.id != callee.def_id)
            || tr
                .methods
                .get(*item_id)
                .is_none_or(|m| m.skip_binder.name.0 != method)
            || imp.generics.types.len() != parameters
            || !callee.generics.const_generics.is_empty()
            || !ptr.generics.const_generics.is_empty()
            || imp.impl_trait.generics.types.len() != implemented
        {
            return Err(unsupported(refusal));
        }
        Ok(Some(TryMethod { kind, callee, imp }))
    }
}

type Flows = BTreeMap<a::LocalId, a::Ty>;

/// Map each branch destination to the type of its original operand.
pub(super) fn branch_flows(
    body: &u::ExprBody,
    classify: impl Fn(&a::Call) -> Result<Option<TryCall>, String>,
    valid: impl Fn(&a::Ty, &a::Ty) -> Result<bool, String>,
) -> Result<Flows, String> {
    let mut flows = BTreeMap::new();
    for block in &body.body {
        if let u::TerminatorKind::Call { call, .. } = &block.terminator.kind
            && classify(call)? == Some(TryCall::Branch)
        {
            let (Some(local), [a::Operand::Move(source) | a::Operand::Copy(source)]) =
                (call.dest.as_local(), call.args.as_slice())
            else {
                return Err(unsupported("`?` operand or destination"));
            };
            if !valid(&call.dest.ty, &source.ty)?
                || flows
                    .insert(local, source.ty.clone())
                    .is_some_and(|ty| ty != source.ty)
            {
                return Err(unsupported("`?` operand type"));
            }
        }
    }
    Ok(flows)
}

/// Replace `flow = branch(value)` with `flow = value` after `branch_flows`
/// checked the operand and recorded the destination's type.
pub(super) fn rewrite_branch(block: &mut u::BlockData, flows: &Flows) {
    let u::TerminatorKind::Call { call, target, .. } = &block.terminator.kind else {
        unreachable!()
    };
    let mut destination = call.dest.clone();
    destination.ty = flows[&destination.as_local().unwrap()].clone();
    block.statements.push(u::Statement::new(
        block.terminator.span,
        u::StatementKind::Assign(
            destination,
            a::Rvalue::Use(call.args[0].clone(), a::WithRetag::No),
        ),
    ));
    block.terminator.kind = u::TerminatorKind::Goto { target: *target };
}

/// Replace a checked `from_residual` call with `None` or `Err(error)`.
pub(super) fn rewrite_residual(
    adt: a::TypeDeclRef,
    block: &mut u::BlockData,
    variant: usize,
    fields: Vec<a::Operand>,
) {
    let u::TerminatorKind::Call { call, target, .. } = &block.terminator.kind else {
        unreachable!()
    };
    let kind = a::AggregateKind::Adt(adt, Some(a::VariantId::from_usize(variant)), None);
    block.statements.push(u::Statement::new(
        block.terminator.span,
        u::StatementKind::Assign(call.dest.clone(), a::Rvalue::Aggregate(kind, fields)),
    ));
    block.terminator.kind = u::TerminatorKind::Goto { target: *target };
}

pub(super) fn field_of(flows: &Flows, place: &a::Place, variant: usize) -> Option<a::LocalId> {
    match &place.kind {
        a::PlaceKind::Projection(inner, a::ProjectionElem::Field(Some(v), field))
            if v.index() == variant && field.index() == 0 =>
        {
            inner.as_local().filter(|l| flows.contains_key(l))
        }
        _ => None,
    }
}

pub(super) fn discriminants(
    body: &u::ExprBody,
    flows: &Flows,
) -> Result<BTreeSet<a::LocalId>, String> {
    // The locals holding a flow's discriminant, `d = @discriminant(flow)`.
    let mut discriminants = BTreeSet::new();
    for block in &body.body {
        for statement in &block.statements {
            if let u::StatementKind::Assign(target, a::Rvalue::Discriminant(place)) =
                &statement.kind
                && place.as_local().is_some_and(|l| flows.contains_key(&l))
                && !target
                    .as_local()
                    .is_some_and(|local| discriminants.insert(local))
            {
                return Err(unsupported("`?` discriminant"));
            }
        }
    }

    Ok(discriminants)
}

/// Uses outside the recognized rewrites must not name any rewritten local.
pub(super) fn forbidden_use(
    item: &impl AstVisitable,
    forbidden: &impl Fn(&a::LocalId) -> bool,
) -> bool {
    let mut found = false;
    item.dyn_visit(|local: &a::LocalId| found |= forbidden(local));
    found
}

pub(super) enum VariantOrder {
    Same,
    Reversed,
}

pub(super) fn is_flow_switch(data: &a::SwitchData, discriminants: &BTreeSet<a::LocalId>) -> bool {
    matches!(&data.scrutinee,
        a::SwitchScrutinee::Value(a::Operand::Move(p) | a::Operand::Copy(p))
            if p.as_local().is_some_and(|l| discriminants.contains(&l)))
}

pub(super) fn rewrite_switch(data: &mut a::SwitchData, order: VariantOrder) -> Result<(), String> {
    for (constant, _) in &mut data.branches {
        let a::ConstantExprKind::Integer(a::IntegerValue::Signed(a::IntTy::Isize, value @ (0 | 1))) =
            *constant.kind()
        else {
            return Err(unsupported("`?` switch constant"));
        };
        if matches!(order, VariantOrder::Reversed) {
            *constant = a::ConstantExpr::new(
                a::ConstantExprKind::Integer(a::IntegerValue::Signed(a::IntTy::Isize, 1 - value)),
                constant.ty().clone(),
            );
        }
    }
    Ok(())
}
