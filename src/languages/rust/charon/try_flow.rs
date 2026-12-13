//! Common ControlFlow checks for the Option and Result rewrites of `?`.
use super::*;

#[derive(Clone, Copy, PartialEq)]
pub(super) enum TryCall {
    Branch,
    FromResidual,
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
