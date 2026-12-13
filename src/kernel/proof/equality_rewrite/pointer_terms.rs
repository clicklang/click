//! Exact, one-pass substitution in pointer comparisons. A conditional
//! producer has no single address, so keep the typed operands while walking.
use super::*;

fn same_pointer(a: &KernelTerm, b: &KernelTerm) -> bool {
    a == b || (a.ty() == b.ty() && a.condition_storage_key() == b.condition_storage_key())
}

fn sides(condition: &StoredConditionTerm, source: Option<&KernelTerm>) -> Option<[KernelTerm; 2]> {
    match condition.operand_view().root().node() {
        KernelTermNode::PointerTermEqual { arguments } => Some(arguments.clone()),
        KernelTermNode::PointerEqual(pair) => Some(
            pair.arguments()
                .clone()
                .map(KernelTerm::shared_pointer_value),
        ),
        KernelTermNode::AddressEqual { arguments, .. } => {
            // A null test retains addresses. Recover only the exact source
            // and its typed null, never a different pointer from an address.
            let from = source?;
            let payload = from.pointer_payload()?;
            let operand = |address: &SharedAddress| {
                if address.syntax_equal(&payload.node().address) {
                    Some(from.clone())
                } else if address.is_null() {
                    Some(KernelTerm::shared_pointer_value(
                        Pointer::new(Address::null(), payload.node().program_type).into_shared(),
                    ))
                } else {
                    None
                }
            };
            Some([operand(&arguments[0])?, operand(&arguments[1])?])
        }
        _ => None,
    }
}

pub(super) fn substitute(
    goal: &Proposition,
    equality: &StoredConditionTerm,
) -> Option<Proposition> {
    let Proposition::ConditionIs(test, truth) = goal else {
        return None;
    };
    let retained = |c: &StoredConditionTerm| {
        matches!(
            c.operand_view().root().node(),
            KernelTermNode::PointerTermEqual { .. }
        )
    };
    if !retained(equality) && !retained(test) {
        return None;
    }
    let [from, to] = sides(equality, None)?;
    if from.ty() != to.ty() {
        return None;
    }
    let mut operands = sides(test, Some(&from))?;
    let mut changed = false;
    for operand in &mut operands {
        let result = operand
            .map_children_cached(
                |term| same_pointer(term, &from).then(|| to.clone()),
                |term| match term.node() {
                    KernelTermNode::If { arguments } if term.ty() == from.ty() => {
                        Some(&arguments[..])
                    }
                    _ => None,
                },
                |term| Ok::<_, ()>(term.clone()),
                |term, children| {
                    Ok(KernelTerm::conditional_raw(
                        term.ty().clone(),
                        children.try_into().expect("three conditional children"),
                    ))
                },
            )
            .ok()?;
        changed |= result != *operand;
        *operand = result;
    }
    changed.then_some(())?;
    Some(Proposition::condition_is(
        StoredConditionTerm::pointer_terms(operands)?,
        *truth,
    ))
}
