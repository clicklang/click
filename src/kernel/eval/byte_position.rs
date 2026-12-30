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
    Address, AddressOffset, CompareRelation, KernelTerm, KernelType, MachineBinaryOp,
    MachineIntegerType, MachineOperandView, SharedMachineIntegerTerm, StoredConditionTerm,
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

/// The conversion `view` is, with the formats it converts between. One between
/// the formats of one width can be the same word read again, with no cast: a
/// product then keeps its own format, and a signed reading can be of an
/// unsigned operand.
fn conversion(
    view: MachineOperandView<'_>,
    format: MachineIntegerType,
) -> Option<(
    MachineIntegerType,
    MachineIntegerType,
    MachineOperandView<'_>,
)> {
    if let Some((_, source, destination, operand)) = view.cast() {
        return Some((source, destination, operand));
    }
    let producer = view.written_producer();
    let source = if let Some((written, ..)) = producer.binary() {
        written
    } else if format == MachineIntegerType::Int64 {
        let MachineOperandView::Shared(root) = producer;
        let KernelType::Program(program) = root.ty() else {
            return None;
        };
        MachineIntegerType::from_program_type(*program)?
    } else {
        return None;
    };
    (source != format && source.bits() == format.bits()).then_some((source, format, producer))
}

/// The same word read in the other format of its width, with no cast.
fn reread(
    index: &SharedMachineIntegerTerm,
    format: MachineIntegerType,
) -> SharedMachineIntegerTerm {
    let word = index.producer().with_machine_observation_type(format);
    MachineOperandView::Shared(&word).retain(format)
}

/// Whether the facts decide `0 <= index`. A signed 64-bit word is also shown
/// nonnegative by its unsigned reading, at most `i64::MAX`.
fn index_is_nonnegative(term: &Scaled, decide: &Decide<'_>) -> bool {
    let holds = |index: SharedMachineIntegerTerm, format, coefficient, constant| {
        let scaled = Scaled {
            index,
            format,
            coefficient,
        };
        nonnegative(&scaled, constant).is_some_and(|condition| decide(&condition) == Some(true))
    };
    holds(term.index.clone(), term.format, 1, 0)
        || term.format == MachineIntegerType::Int64
            && holds(
                reread(&term.index, MachineIntegerType::UInt64),
                MachineIntegerType::UInt64,
                -1,
                i64::MAX.into(),
            )
}

/// The operand's value as `c * x + k` over the integers. Arithmetic is taken
/// apart, and a conversion read through, only where the facts decide that the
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
    let Some((least, greatest)) = limits(format) else {
        return whole();
    };
    // `0 <= coefficient * index + constant`, which `0 <= index` shows where
    // neither is negative.
    let holds = |scaled: &Scaled, constant: i128| {
        nonnegative(scaled, constant).is_some_and(|condition| decide(&condition) == Some(true))
            || scaled.coefficient > 0 && constant >= 0 && index_is_nonnegative(scaled, decide)
    };
    let negated = |scaled: &Scaled| Scaled {
        coefficient: -scaled.coefficient,
        ..scaled.clone()
    };
    // `scaled + constant` is a value of `format`, so the arithmetic is exact.
    let fits = |scaled: &Option<Scaled>, constant: i128| match scaled {
        None => (least..=greatest).contains(&constant),
        Some(scaled) => {
            holds(scaled, constant - least) && holds(&negated(scaled), greatest - constant)
        }
    };
    // A conversion that keeps the value: every value its operand may have, or
    // the operand's bounds are decided.
    let kept = |view: MachineOperandView<'_>| {
        let (source, destination, operand) = conversion(view, format)?;
        let (from, to) = limits(source)?;
        // A narrowing to one word is stored as unsigned and can be read as
        // signed. A value within both formats is the same in either.
        if destination.bits() != format.bits() {
            return None;
        }
        let written = limits(destination)?;
        let (least, greatest) = (least.max(written.0), greatest.min(written.1));
        let index = Scaled {
            index: operand.retain(source),
            format: source,
            coefficient: 1,
        };
        // The operand taken apart is the same value, and its index can have
        // the bound the operand as a whole has not: `z` in `(long)(z * 4)`.
        let value = exact(operand, source, decide);
        let bounded = |sign: i128, limit: i128| {
            let signed = |scaled: &Scaled| Scaled {
                coefficient: sign * scaled.coefficient,
                ..scaled.clone()
            };
            holds(&signed(&index), limit)
                || match &value {
                    (None, constant) => sign * constant + limit >= 0,
                    (Some(inner), constant) => holds(&signed(inner), sign * constant + limit),
                }
        };
        ((from >= least || bounded(1, -least)) && (to <= greatest || bounded(-1, greatest)))
            .then_some(value)
    };
    // Taking the sum apart below drops a conversion between the formats of one
    // width. Read `z as int64`, and the `0 - (z as int64)` of a step back, first.
    if let Some(value) = kept(view) {
        return value;
    }
    if let Some((written, MachineBinaryOp::Subtract, [zero, operand])) = view.binary()
        && written == format
        && zero.int64_constant() == Some(0)
        && let Some((scaled, constant)) = kept(operand)
    {
        let scaled = scaled.as_ref().map(negated);
        if fits(&scaled, -constant) {
            return (scaled, -constant);
        }
    }
    let Some((terms, constant)) = affine_index_terms_views(format, &[(view, 1)]) else {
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
    let combined = kept(scaled.index.operand_view()).and_then(|(inner, offset)| {
        let factor = scaled.coefficient;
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
    });
    let scaled = Some(scaled);
    // The converted operand can show what the converted term does not.
    if (scaled.as_ref().map(|term| term.coefficient), constant) != (Some(1), 0)
        && !fits(&scaled, constant)
        && !combined
            .as_ref()
            .is_some_and(|(inner, offset)| fits(inner, *offset))
    {
        return whole();
    }
    combined.unwrap_or((scaled, constant))
}

/// Whether two readings of one 64-bit word have the same value.
fn same_value(left: &Scaled, right: &Scaled, decide: &Decide<'_>) -> bool {
    let (signed, unsigned) = match (left.format, right.format) {
        (MachineIntegerType::Int64, MachineIntegerType::UInt64) => (left, right),
        (MachineIntegerType::UInt64, MachineIntegerType::Int64) => (right, left),
        _ => return false,
    };
    reread(&signed.index, unsigned.format) == unsigned.index && index_is_nonnegative(signed, decide)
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
            // The signed and unsigned readings of one word that both hold.
            None => match terms
                .iter_mut()
                .find(|term| same_value(term, &scaled, decide))
            {
                Some(term) => term.coefficient = term.coefficient.checked_add(coefficient)?,
                None => terms.push(Scaled {
                    coefficient,
                    ..scaled
                }),
            },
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
        [scaled] => {
            let order = nonnegative(scaled, constant)?;
            // The unsigned reading of a signed word can show its sign. A bound
            // that is decided as it stands is returned: the path records it.
            let shown_unsigned = scaled.coefficient > 0
                && constant >= 0
                && decide(&order) != Some(true)
                && index_is_nonnegative(scaled, decide);
            Some(if shown_unsigned {
                StoredConditionTerm::constant(true)
            } else {
                order
            })
        }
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
            // Two signed readings of words the facts bound as unsigned.
            if upper.format == MachineIntegerType::Int64
                && decide(&order) != Some(true)
                && sum_is_nonnegative(lower, upper, constant, decide)
            {
                return Some(StoredConditionTerm::constant(true));
            }
            // `lower <= upper + 1` and beyond have no comparison of the two
            // indices. `lower <= upper` shows them where it is known.
            if slack <= 0 {
                Some(order)
            } else {
                (decide(&order) == Some(true)).then(|| StoredConditionTerm::constant(true))
            }
        }
        [first, second] => sum_is_nonnegative(first, second, constant, decide)
            .then(|| StoredConditionTerm::constant(true)),
        _ => None,
    }
}

/// Whether the facts decide `index <= most`.
fn index_is_at_most(term: &Scaled, most: i128, decide: &Decide<'_>) -> bool {
    let negated = Scaled {
        coefficient: -1,
        ..term.clone()
    };
    nonnegative(&negated, most).is_some_and(|condition| decide(&condition) == Some(true))
}

/// Whether the facts decide `0 <= first + second + constant` for two indices
/// no single comparison relates: of different formats, or with coefficients
/// that differ. `first` has the smaller coefficient.
fn sum_is_nonnegative(
    first: &Scaled,
    second: &Scaled,
    constant: i128,
    decide: &Decide<'_>,
) -> bool {
    let nonnegative_index = |term: &Scaled| index_is_nonnegative(term, decide);
    if first.coefficient > 0 {
        return constant >= 0 && nonnegative_index(first) && nonnegative_index(second);
    }
    // `a * x <= b * y` for `0 < a <= b` follows from `x <= y` and `0 <= y`,
    // and `a * x + a <= b * y` from `x < y`.
    let step = -first.coefficient;
    if second.coefficient < step {
        return false;
    }
    let relation = if constant >= 0 {
        CompareRelation::LessEqual
    } else if constant >= -step {
        CompareRelation::LessThan
    } else {
        return false;
    };
    // Compare in the format C converts both operands to, where that keeps the
    // converted value.
    let rank = |format| match format {
        MachineIntegerType::Int32 => 0,
        MachineIntegerType::UInt32 => 1,
        MachineIntegerType::Int64 => 2,
        _ => 3,
    };
    let common = if rank(first.format) < rank(second.format) {
        second.format
    } else {
        first.format
    };
    let kept = |term: &Scaled, common, least_matters: bool| {
        let limits = limits(term.format).zip(limits(common));
        term.format == common
            || limits.is_some_and(|((from, to), (least, greatest))| {
                (to <= greatest || index_is_at_most(term, greatest, decide))
                    && (from >= least || !least_matters || nonnegative_index(term))
            })
    };
    let ordered = |common, recast: [bool; 2]| {
        let convert = |term: &Scaled, recast: bool| {
            if term.format == common {
                term.index.clone()
            } else if term.format.bits() == common.bits() && !recast {
                reread(&term.index, common)
            } else {
                term.index.checking_cast_operand(common)
            }
        };
        let [low, high] = [convert(first, recast[0]), convert(second, recast[1])];
        let order = condition_for_operand_views(
            common,
            relation,
            [low.operand_view(), high.operand_view()],
        );
        // A stated comparison keeps the cast it was written with.
        let written = || {
            let sides = [(first, recast[0]), (second, recast[1])].map(|(term, recast)| {
                let index = term.index.producer();
                if recast {
                    index.checking_legacy_machine_conversion(term.format, common)
                } else {
                    index.with_machine_observation_type(common)
                }
            });
            let sides = [&sides[0], &sides[1]].map(MachineOperandView::Shared);
            StoredConditionTerm::machine_compare_views(common, relation, sides)
        };
        decide(&order) == Some(true) || recast.contains(&true) && decide(&written()) == Some(true)
    };
    let shown = |common| {
        // The facts name a word in its own format, or cast to the other.
        let spellings = |term: &Scaled| {
            let both = term.format != common && term.format.bits() == common.bits();
            if both { &[false, true][..] } else { &[false] }
        };
        // A negative `x` converts to a word above it, so `x <= y` still holds.
        kept(first, common, false)
            && kept(second, common, true)
            && spellings(first).iter().any(|low| {
                spellings(second)
                    .iter()
                    .any(|high| ordered(common, [*low, *high]))
            })
    };
    // A step back reads an unsigned index as signed, and a bound can be
    // written in either 64-bit format.
    let wide = |format: MachineIntegerType| format.bits() == 64;
    (second.coefficient == step || nonnegative_index(second))
        && (shown(common)
            || wide(common)
                && [MachineIntegerType::UInt64, MachineIntegerType::Int64]
                    .into_iter()
                    .any(|format| format != common && shown(format)))
}
