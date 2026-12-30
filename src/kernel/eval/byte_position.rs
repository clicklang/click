//! Exact byte positions, compared as mathematical integers.
//!
//! `(unsigned char *)p + n * 4` and the end of `p[0..n]` name the same byte,
//! but the first scales a 64-bit product by one and the second scales `n` by
//! four. A product is read as `4 * n` only where the facts decide that it
//! does not wrap; otherwise the product is one opaque index. Nothing here
//! changes a term: it chooses which comparisons answer or are owed.

use crate::kernel::assumptions::affine_index_terms_views;
use crate::kernel::machine_integer::comparison::condition_for_operand_views;
use crate::kernel::primitives::{OffsetTree, OffsetView};
use crate::kernel::{
    Address, AddressOffset, CompareRelation, KernelTerm, MachineIntegerType, MachineOperandView,
    SharedMachineIntegerTerm, StoredConditionTerm,
};

/// `coefficient * index`, the index read in its own format.
#[derive(Clone)]
struct Scaled {
    index: SharedMachineIntegerTerm,
    format: MachineIntegerType,
    coefficient: i128,
}

type Decide<'a> = dyn Fn(&StoredConditionTerm) -> Option<bool> + 'a;

fn limits(format: MachineIntegerType) -> Option<(i128, i128)> {
    match format {
        MachineIntegerType::Int32 => Some((i32::MIN.into(), i32::MAX.into())),
        MachineIntegerType::Int64 => Some((i64::MIN.into(), i64::MAX.into())),
        MachineIntegerType::UInt32 => Some((0, u32::MAX.into())),
        MachineIntegerType::UInt64 => Some((0, u64::MAX.into())),
        _ => None,
    }
}

/// `0 <= coefficient * index + constant`, as one bound on the index.
fn nonnegative(scaled: &Scaled, constant: i128) -> Option<StoredConditionTerm> {
    let format = scaled.format;
    let (least, greatest) = limits(format)?;
    let rising = scaled.coefficient > 0;
    let quotient = constant.div_euclid(scaled.coefficient.checked_abs()?);
    let bound = if rising { -quotient } else { quotient };
    let (always, never) = if rising {
        (bound <= least, bound > greatest)
    } else {
        (bound >= greatest, bound < least)
    };
    if always || never {
        return Some(StoredConditionTerm::constant(always));
    }
    let bits = match format {
        MachineIntegerType::Int32 | MachineIntegerType::UInt32 => u128::from(bound as u32),
        _ => u128::from(bound as u64),
    };
    let bound = KernelTerm::written_machine_literal(format, bits);
    let mut sides = [
        scaled.index.operand_view(),
        MachineOperandView::Shared(&bound),
    ];
    if rising {
        sides.reverse();
    }
    Some(condition_for_operand_views(
        format,
        CompareRelation::LessEqual,
        sides,
    ))
}

/// The operand's value as `c * x + k` over the integers. Arithmetic is taken
/// apart, and a widening read through, only where the facts decide that the
/// value is kept.
fn exact(
    view: MachineOperandView<'_>,
    format: MachineIntegerType,
    decide: &Decide<'_>,
) -> (Option<Scaled>, i128) {
    let opaque = |index: MachineOperandView<'_>| Scaled {
        index: index.retain(format),
        format,
        coefficient: 1,
    };
    let whole = || (Some(opaque(view)), 0);
    let (Some((least, greatest)), Some((terms, constant))) = (
        limits(format),
        affine_index_terms_views(format, &[(view, 1)]),
    ) else {
        return whole();
    };
    let constant = i128::from(constant);
    let mut terms = terms.into_iter();
    let scaled = match (terms.next(), terms.next()) {
        (None, _) if (least..=greatest).contains(&constant) => return (None, constant),
        (Some((atom, coefficient)), None) => Scaled {
            coefficient: coefficient.into(),
            ..opaque(atom.operand_view())
        },
        _ => return whole(),
    };
    let holds = |scaled: &Scaled, constant| {
        nonnegative(scaled, constant).is_some_and(|condition| decide(&condition) == Some(true))
    };
    let negated = Scaled {
        coefficient: -scaled.coefficient,
        ..scaled.clone()
    };
    if (scaled.coefficient, constant) != (1, 0)
        && !(holds(&scaled, constant - least) && holds(&negated, greatest - constant))
    {
        return whole();
    }
    // A conversion that keeps every value its operand may have.
    if let Some((_, source, destination, operand)) = scaled.index.operand_view().cast()
        && destination == format
        && let Some((from, to)) = limits(source)
        && to <= greatest
        && (from >= least
            || holds(
                &Scaled {
                    index: operand.retain(source),
                    format: source,
                    coefficient: 1,
                },
                -least,
            ))
    {
        let (inner, offset) = exact(operand, source, decide);
        let factor = scaled.coefficient;
        let combined = || {
            let offset = offset.checked_mul(factor)?.checked_add(constant)?;
            let Some(inner) = inner else {
                return Some((None, offset));
            };
            let coefficient = inner.coefficient.checked_mul(factor)?;
            Some((
                Some(Scaled {
                    coefficient,
                    ..inner
                }),
                offset,
            ))
        };
        return combined().unwrap_or((Some(scaled), constant));
    }
    (Some(scaled), constant)
}

/// Adds `sign * offset` to the sum `terms + constant`, like indices combined.
fn add_offset(
    offset: &AddressOffset,
    sign: i128,
    decide: &Decide<'_>,
    terms: &mut Vec<Scaled>,
    constant: &mut i128,
) -> Option<()> {
    let (index, width, format) = match offset.view() {
        OffsetView::Constant(value) => {
            *constant = constant.checked_add(sign * i128::from(value))?;
            return Some(());
        }
        OffsetView::Variable(_) => return None,
        OffsetView::Add(left, right) => {
            add_offset(left, sign, decide, terms, constant)?;
            return add_offset(right, sign, decide, terms, constant);
        }
        OffsetView::Int32Scaled { index, byte_width } => {
            (index, byte_width, MachineIntegerType::Int32)
        }
        OffsetView::Int64Scaled {
            index,
            byte_width,
            unsigned: true,
        } => (index, byte_width, MachineIntegerType::UInt64),
        OffsetView::Int64Scaled {
            index, byte_width, ..
        } => (index, byte_width, MachineIntegerType::Int64),
    };
    let factor = sign * i128::from(width);
    let (scaled, shift) = exact(index.operand_view(), format, decide);
    *constant = constant.checked_add(shift.checked_mul(factor)?)?;
    if let Some(scaled) = scaled {
        let coefficient = scaled.coefficient.checked_mul(factor)?;
        match terms
            .iter_mut()
            .find(|term| term.index == scaled.index && term.format == scaled.format)
        {
            Some(term) => term.coefficient = term.coefficient.checked_add(coefficient)?,
            None => terms.push(Scaled {
                coefficient,
                ..scaled
            }),
        }
    }
    Some(())
}

/// One condition equivalent to `low <= high` as exact byte positions in one
/// block, or `None` where no single comparison states it.
pub(in crate::kernel) fn position_order(
    low: &Address,
    high: &Address,
    decide: &Decide<'_>,
) -> Option<StoredConditionTerm> {
    if low.base != high.base {
        return None;
    }
    let (mut terms, mut constant) = (Vec::new(), 0);
    add_offset(&high.offset, 1, decide, &mut terms, &mut constant)?;
    add_offset(&low.offset, -1, decide, &mut terms, &mut constant)?;
    terms.retain(|term| term.coefficient != 0);
    terms.sort_by_key(|term| term.coefficient);
    match terms.as_slice() {
        [] => Some(StoredConditionTerm::constant(constant >= 0)),
        [scaled] => nonnegative(scaled, constant),
        [lower, upper]
            if upper.format == lower.format && upper.coefficient == -lower.coefficient =>
        {
            // lower - upper <= constant / coefficient
            let slack = constant.div_euclid(upper.coefficient);
            let relation = match slack {
                -1 => CompareRelation::LessThan,
                0.. => CompareRelation::LessEqual,
                _ => return None,
            };
            let order = condition_for_operand_views(
                upper.format,
                relation,
                [lower.index.operand_view(), upper.index.operand_view()],
            );
            // `lower <= upper + 1` and beyond have no comparison of the two
            // indices. `lower <= upper` shows them where it is known.
            if slack <= 0 {
                Some(order)
            } else {
                (decide(&order) == Some(true)).then(|| StoredConditionTerm::constant(true))
            }
        }
        _ => None,
    }
}
