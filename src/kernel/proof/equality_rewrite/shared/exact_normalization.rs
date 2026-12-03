//! Smart constructors used by exact-load normalization, preserving native syntax.
use super::*;

pub(crate) fn normalize_node(node: &KernelTerm, children: &[KernelTerm]) -> Option<KernelTerm> {
    normalize_node_comparing(node, children, crate::kernel::shared_machine_syntax_equal)
}

/// Rebuild a selected operator using the retained predicate's operand equality.
pub(crate) fn normalize_selected_node(
    node: &KernelTerm,
    children: &[KernelTerm],
) -> Option<KernelTerm> {
    normalize_node_comparing(node, children, |left, right| {
        MachineOperandView::Shared(left).same_predicate_operand(MachineOperandView::Shared(right))
    })
}

fn normalize_node_comparing(
    node: &KernelTerm,
    children: &[KernelTerm],
    equal: fn(&KernelTerm, &KernelTerm) -> bool,
) -> Option<KernelTerm> {
    let result = match node.node() {
        KernelTermNode::MachineBinary {
            format: ty,
            operator,
            ..
        } => {
            let [left, right] = children else { return None };
            if matches!(ty, T::Int32 | T::UInt32) {
                binary32(*ty, *operator, left.clone(), right.clone(), equal)
            } else {
                transport_binary_comparing(*ty, *operator, left.clone(), right.clone(), equal)
            }
        }
        KernelTermNode::MachineUnary {
            format: ty,
            operator,
            ..
        } if matches!(ty, T::Int32 | T::UInt32) => {
            let operand = children.first()?;
            if let Some(bits) = word(operand) {
                constant(*ty, u64::from(!bits))
            } else if let KernelTermNode::MachineUnary {
                format: inner,
                operator: inner_op,
                operand: child,
            } = operand.node()
                && inner == ty
                && inner_op == operator
            {
                child.clone()
            } else {
                KernelTerm::machine_unary_shared(*ty, *operator, restyle(*ty, operand.clone()))
            }
        }
        _ => return transport_node(node, children),
    };
    Some(result.with_machine_observation_type(format(node)))
}

fn binary32(
    ty: T,
    op: O,
    left: KernelTerm,
    right: KernelTerm,
    equal: fn(&KernelTerm, &KernelTerm) -> bool,
) -> KernelTerm {
    if let (Some(a), Some(b)) = (left.machine_literal(), right.machine_literal()) {
        return KernelTerm::checked_word32_literal_binary(ty, op, (&left, &a), (&right, &b));
    }
    if matches!(op, O::Add | O::Subtract) {
        return sum32(ty, op, left, right, equal);
    }
    let (left, right) = (restyle(ty, left), restyle_binary_right(ty, op, right));
    let (a, b) = (word(&left), word(&right));
    match op {
        O::Divide if b == Some(1) => return left,
        O::ShiftRight if b == Some(0) => return left,
        O::ShiftLeft if ty == T::Int32 => {
            return KernelTerm::machine_binary_shared(ty, op, [left, right]);
        }
        O::BitwiseAnd | O::BitwiseOr if equal(&left, &right) => {
            return left;
        }
        O::BitwiseOr => match (a, b) {
            (_, Some(0)) => return left,
            (Some(0), _) => return right,
            (_, Some(u32::MAX)) | (Some(u32::MAX), _) => return constant(ty, u64::from(u32::MAX)),
            _ => {}
        },
        O::BitwiseXor => return KernelTerm::checked_word32_xor(ty, left, right),
        _ => {}
    }
    binary(ty, op, left, right)
}

// Follow the native cancellation order. Each subtraction iteration removes
// selected addends; shared syntax equality is memoized independently of facts.
fn sum32(
    ty: T,
    op: O,
    mut left: KernelTerm,
    mut right: KernelTerm,
    equal: fn(&KernelTerm, &KernelTerm) -> bool,
) -> KernelTerm {
    'reduce: loop {
        crate::instrumentation::record_deterministic_work(1);
        (left, right) = (restyle(ty, left), restyle(ty, right));
        if let (Some(a), Some(b)) = (word(&left), word(&right)) {
            return constant(
                ty,
                u64::from(if op == O::Add {
                    a.wrapping_add(b)
                } else {
                    a.wrapping_sub(b)
                }),
            );
        }
        if op == O::Add {
            for (sum, other) in [(&right, &left), (&left, &right)] {
                if let Some([base, sub]) = binary_parts(sum, ty, O::Subtract)
                    && equal(sub, other)
                {
                    return base.clone();
                }
            }
            for (negation, sum) in [(&left, &right), (&right, &left)] {
                if let (Some([zero, sub]), Some([a, b])) = (
                    binary_parts(negation, ty, O::Subtract),
                    binary_parts(sum, ty, O::Add),
                ) && word(zero) == Some(0)
                {
                    if equal(sub, a) {
                        return b.clone();
                    }
                    if equal(sub, b) {
                        return a.clone();
                    }
                }
            }
            if word(&right) == Some(0) {
                return left;
            }
            if word(&left) == Some(0) {
                return right;
            }
        } else {
            if word(&right) == Some(0) {
                return left;
            }
            if equal(&left, &right) {
                return constant(ty, 0);
            }
            if let (Some([a, b]), Some([c, d])) = (
                binary_parts(&left, ty, O::Add),
                binary_parts(&right, ty, O::Add),
            ) {
                let reduced = [(a, c, b, d), (a, d, b, c), (b, c, a, d), (b, d, a, c)]
                    .into_iter()
                    .find_map(|(x, y, rest_left, rest_right)| {
                        equal(x, y).then(|| (rest_left.clone(), rest_right.clone()))
                    });
                if let Some(reduced) = reduced {
                    (left, right) = reduced;
                    continue 'reduce;
                }
            }
            if let Some([a, b]) = binary_parts(&left, ty, O::Add) {
                if equal(a, &right) {
                    return b.clone();
                }
                if equal(b, &right) {
                    return a.clone();
                }
            }
            if let Some([a, b]) = binary_parts(&right, ty, O::Add) {
                if equal(&left, a) {
                    (left, right) = (constant(ty, 0), b.clone());
                    continue 'reduce;
                }
                if equal(&left, b) {
                    (left, right) = (constant(ty, 0), a.clone());
                    continue 'reduce;
                }
            }
        }
        return KernelTerm::machine_binary_shared(ty, op, [left, right]);
    }
}
