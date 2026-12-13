//! A narrowing integer conversion denotes its operand inside the
//! destination's range.
//!
//! C converts an integer to a narrower type, or between the two signednesses
//! of one width, modulo 2^N (the generic machine cast; see
//! `conversion::convert_value`). When the operand's value
//! lies in the destination's range the conversion changes nothing, and its result is the
//! operand's own carrier: the same 32-bit word for a source that fits in 32
//! bits, the low word for a 64-bit source. This module states that identity
//! once, as the range conditions the context must decide, and both the smart
//! search and the checked proof reach it through the one
//! `PureFactContext::decide` (by way of `simplify_bitvector_under_assumptions`)
//! and `signed_interval` they already share.
//!
//! Soundness. Let `n` be the source value the operand carrier `v` denotes and
//! `[lo, hi]` the destination range, with the destination one or two bytes
//! wide. If `lo <= n <= hi` then `n mod 2^N` read in the destination is `n`,
//! and the destination's 32-bit carrier of `n` is `n` sign-extended to 32
//! bits. A source of at most 32 bits carries `n` exactly in its word (signed
//! sources sign-extend, unsigned ones zero-extend, and an unsigned 32-bit `n`
//! at most `hi < 2^31` has the same word); a 64-bit source's low word is `n`
//! because `|n| < 2^31`. The conditions below are exactly `lo <= n` (omitted
//! for an unsigned source, whose `n` is never below `lo <= 0`) and `n <= hi`
//! in the source's own comparison. Each is one memoized decision about the
//! operand; nothing else in the context is visited.
use super::*;
use crate::kernel::CompareRelation;
use crate::kernel::MachineCastSpelling;
use crate::kernel::MachineIntegerType as Ty;

/// One bound a narrowing conversion's operand must meet to be unchanged.
/// Any one of `conditions` establishes it: a bound on a one- or two-byte
/// unsigned value may be stated in either order.
pub(in crate::kernel) struct NarrowedCastBound {
    pub(in crate::kernel) lower: bool,
    pub(in crate::kernel) conditions: Vec<StoredConditionTerm>,
}

/// The bounds under which `cast(value)` from `source` to `destination`
/// denotes its operand, and the carrier it then equals. A bound the source
/// type already meets is omitted: `(unsigned char)c` for a `signed char` `c`
/// needs only `c >= 0`. `None` for a conversion this rule does not cover: a
/// destination wider than two bytes, a 128-bit source, or a conversion
/// that cannot change the value (whose node `IntegerTerm::from_machine`
/// already unwraps).
pub(in crate::kernel) fn narrowed_cast_identity(
    value: MachineOperandView<'_>,
    source: Ty,
    destination: Ty,
) -> Option<(Vec<NarrowedCastBound>, KernelTerm)> {
    let bits = destination.format().bits();
    if !matches!(bits, 8 | 16)
        || destination.format().contains(source.format())
        || source.format().bits() > 64
    {
        return None;
    }
    let (lo, hi) = if destination.format().is_signed() {
        (-(1i64 << (bits - 1)), (1i64 << (bits - 1)) - 1)
    } else {
        (0, (1i64 << bits) - 1)
    };
    let source_signed = source.format().is_signed();
    let source_bits = source.format().bits();
    // Unsigned sources are never below `lo <= 0`; a signed source is below
    // it only when its own minimum is.
    let needs_lower = source_signed && -(1i128 << (source_bits - 1)) < i128::from(lo);
    let source_max = if source_signed {
        (1i128 << (source_bits - 1)) - 1
    } else {
        (1i128 << source_bits) - 1
    };
    let needs_upper = source_max > i128::from(hi);
    // A constant operand keeps its comparison unfolded, so a checked
    // conversion that fails on it names the value and the endpoint rather
    // than `false`; a symbolic one keeps the established spelling.
    let constant = value.written_literal().is_some();
    let word = |bound: i64| KernelTerm::machine_word(Ty::Int32, u128::from(bound as i32 as u32));
    let word64 =
        |format: Ty, bound: i64| KernelTerm::machine_word(format, u128::from(bound as u64));
    let written = |format, relation, left: MachineOperandView<'_>, right: &KernelTerm| {
        StoredConditionTerm::written_machine_comparison(
            format,
            relation,
            [left, MachineOperandView::Shared(right)],
        )
    };
    let word32 = |relation, v: MachineOperandView<'_>, b: i64| {
        if constant {
            written(Ty::Int32, relation, v, &word(b))
        } else {
            StoredConditionTerm::word32_compare_views(
                Ty::Int32,
                relation,
                [v, MachineOperandView::Shared(&word(b))],
            )
        }
    };
    let unsigned_le = |v: MachineOperandView<'_>, b: i64| match v.written_word32() {
        Some(c) => written(
            Ty::UInt64,
            CompareRelation::LessEqual,
            MachineOperandView::Shared(&word64(Ty::UInt64, i64::from(c))),
            &word64(Ty::UInt64, b),
        ),
        None => StoredConditionTerm::word32_compare_views(
            Ty::UInt32,
            CompareRelation::LessEqual,
            [v, MachineOperandView::Shared(&word(b))],
        ),
    };
    let int64 = |relation, v: MachineOperandView<'_>, b: i64| {
        let bound = word64(Ty::Int64, b);
        if constant {
            written(Ty::Int64, relation, v, &bound)
        } else {
            StoredConditionTerm::signed_word64_order_views(
                relation,
                v,
                MachineOperandView::Shared(&bound),
            )
        }
    };
    let uint64_le = |v: MachineOperandView<'_>, b: i64| {
        let bound = word64(Ty::UInt64, b);
        if constant {
            written(Ty::UInt64, CompareRelation::LessEqual, v, &bound)
        } else {
            StoredConditionTerm::unsigned_word64_order_views(
                CompareRelation::LessEqual,
                v,
                MachineOperandView::Shared(&bound),
            )
        }
    };
    // An 8- or 16-bit operand is native: its bounds and carrier read its
    // 32-bit widening, the word C's promotion gives it.
    let root = match value {
        MachineOperandView::Shared(root) => root.clone(),
        MachineOperandView::Old(_) => KernelTerm::retained_machine_operand(source, value),
    };
    let widened = (source_bits < 32)
        .then(|| root.checking_machine_cast_preserving_sign_pairs(source, Ty::Int32));
    let value = match &widened {
        Some(widened) => MachineOperandView::Shared(widened),
        None => value,
    };
    let (lower, upper) = match source {
        Ty::Int8 | Ty::Int16 | Ty::Int32 => (
            vec![word32(CompareRelation::GreaterEqual, value, lo)],
            vec![word32(CompareRelation::LessEqual, value, hi)],
        ),
        // The word of a one- or two-byte unsigned value is its zero
        // extension, so the signed order reads the value itself.
        Ty::UInt8 | Ty::UInt16 => (
            Vec::new(),
            vec![
                word32(CompareRelation::LessEqual, value, hi),
                unsigned_le(value, hi),
            ],
        ),
        Ty::UInt32 => (Vec::new(), vec![unsigned_le(value, hi)]),
        Ty::Int64 => (
            vec![int64(CompareRelation::GreaterEqual, value, lo)],
            vec![int64(CompareRelation::LessEqual, value, hi)],
        ),
        Ty::UInt64 => (Vec::new(), vec![uint64_le(value, hi)]),
        Ty::Int128 | Ty::UInt128 => return None,
    };
    let carrier = match (widened, source_bits) {
        (Some(widened), _) => widened,
        (None, 64) => root.checking_legacy_machine_conversion(source, Ty::UInt32),
        (None, _) => root,
    };
    let mut bounds = Vec::new();
    if needs_lower {
        bounds.push(NarrowedCastBound {
            lower: true,
            conditions: lower,
        });
    }
    if needs_upper {
        bounds.push(NarrowedCastBound {
            lower: false,
            conditions: upper,
        });
    }
    Some((bounds, carrier))
}

/// The written carrier `narrowed_cast_identity` names, for the native
/// rewriting walks that still produce written words.
// TODO(M5-delete): native callers: `simplify_bitvector_under_assumptions`
// (decision.rs), the assumed-condition path in assumptions.rs, and
// `TermRewrite::narrowed_cast_carrier` (term_rewrite.rs).
pub(in crate::kernel) fn narrowed_cast_written_carrier(
    value: &crate::kernel::OldMachineTerm,
    source: Ty,
) -> crate::kernel::OldMachineTerm {
    use crate::kernel::OldMachineTerm as Word;
    match source.format().bits() {
        8 | 16 => Word::machine_integer_cast(source, Ty::Int32, value.clone()),
        64 => Word::uint32_from_64(value.clone()),
        _ => value.clone(),
    }
}

impl PureFactContext {
    /// The 32-bit word the widening of a narrowing conversion,
    /// `widen(conv(v))` into `int32` or `uint32`, equals when the context
    /// decides every range condition of [`narrowed_cast_identity`]: the
    /// operand's own word. The narrowing itself is a value of its own width
    /// and has no other carrier; its widening is where C reads it as a word.
    // TODO(M5-delete): native callers in `simplify_bitvector_under_assumptions`
    // and the assumed-condition path in assumptions.rs; the shared rule is
    // `narrowed_cast_carrier_view`.
    pub(in crate::kernel) fn narrowed_cast_carrier(
        &self,
        term: &OldMachineTerm,
    ) -> Option<OldMachineTerm> {
        let (_, narrowed) = term.narrow_widening32_operand()?;
        let OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            value,
            from: source,
            to: destination,
        } = narrowed
        else {
            return None;
        };
        let (bounds, _) =
            narrowed_cast_identity(MachineOperandView::Old(value), *source, *destination)?;
        let carrier = narrowed_cast_written_carrier(value, *source);
        bounds
            .iter()
            .all(|bound| {
                bound.conditions.iter().any(|condition| {
                    self.decide_boolean_operand(condition.producer_view()) == Some(true)
                })
            })
            .then_some(carrier)
    }

    /// The signed interval of a narrowing conversion of a source of at most
    /// 32 bits: the operand's interval moved by the multiple of 2^N that
    /// brings it into the destination range, when one multiple does for the
    /// whole interval, and otherwise the destination range.
    pub(super) fn narrowed_cast_interval_view(
        &self,
        term: MachineOperandView<'_>,
    ) -> Option<(i64, i64)> {
        let (MachineCastSpelling::Generic, source, destination, value) = term.cast()? else {
            return None;
        };
        if !matches!(destination.format().bits(), 8 | 16)
            || destination.format().contains(source.format())
            || source.format().bits() > 64
        {
            return None;
        }
        let bits = destination.format().bits();
        let modulus = 1i64 << bits;
        let lo = if destination.format().is_signed() {
            -(modulus / 2)
        } else {
            0
        };
        let full = (lo, lo + modulus - 1);
        let operand = match source {
            Ty::Int8 | Ty::Int16 | Ty::Int32 | Ty::UInt8 | Ty::UInt16 => {
                self.signed_interval_view(value)
            }
            // A nonnegative signed reading of a 32-bit unsigned word is its
            // value; a word whose sign bit may be set is not bounded here.
            Ty::UInt32 => self
                .signed_interval_view(value)
                .filter(|(lower, _)| *lower >= 0),
            _ => None,
        };
        let Some((lower, upper)) = operand else {
            return Some(full);
        };
        let shift = (lower - lo).div_euclid(modulus);
        if (upper - lo).div_euclid(modulus) != shift {
            return Some(full);
        }
        Some((lower - shift * modulus, upper - shift * modulus))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{KernelMachineLiteral, KernelType, MachineIntegerConstant, Variable};
    use MachineOperandView as V;

    const NARROW: [Ty; 4] = [Ty::Int8, Ty::UInt8, Ty::Int16, Ty::UInt16];
    const SOURCES: [Ty; 8] = [
        Ty::Int8,
        Ty::UInt8,
        Ty::Int16,
        Ty::UInt16,
        Ty::Int32,
        Ty::UInt32,
        Ty::Int64,
        Ty::UInt64,
    ];

    fn constant(ty: Ty, value: i128) -> Option<KernelTerm> {
        Some(KernelMachineLiteral::constant_term(
            MachineIntegerConstant::from_signed(ty.format(), value)?,
        ))
    }

    fn int32_variable(id: u64) -> KernelTerm {
        KernelTerm::variable(KernelType::Program(Ty::Int32.program_type()), Variable(id))
    }

    fn int32(value: i32) -> KernelTerm {
        KernelTerm::machine_word(Ty::Int32, u128::from(value as u32))
    }

    fn int32_compare(
        relation: CompareRelation,
        left: &KernelTerm,
        right: &KernelTerm,
    ) -> StoredConditionTerm {
        StoredConditionTerm::word32_compare_views(
            Ty::Int32,
            relation,
            [V::Shared(left), V::Shared(right)],
        )
    }

    /// `widen(conv(x))`: a narrowing of `x` read back as its 32-bit word.
    fn narrowed_word(x: &KernelTerm, narrow: Ty) -> KernelTerm {
        x.checking_machine_cast(Ty::Int32, narrow)
            .checking_machine_cast(narrow, Ty::Int32)
    }

    fn samples(ty: Ty) -> Vec<i128> {
        let (min, max) = ty.format().bounds();
        let (min, max) = (i128::try_from(min).unwrap(), i128::try_from(max).unwrap());
        let mut values = vec![min, min + 1, max - 1, max, 0, 1, -1];
        for edge in [128i128, 256, 32768, 65536, 1 << 31, 1 << 32] {
            values.extend([-edge - 1, -edge, -edge + 1, edge - 1, edge, edge + 1]);
        }
        values.retain(|value| (min..=max).contains(value));
        values
    }

    // Oracle: the bounds hold exactly when the source value is in the
    // destination range, and then the carrier is the modulo conversion,
    // which is the value itself.
    #[test]
    fn narrowed_cast_bounds_hold_exactly_inside_the_destination_range() {
        let _session = crate::kernel::VerificationSession::enter();
        let wide_bits = KernelTerm::machine_word(Ty::UInt32, u128::from(u32::MAX));
        let (bounds, _) =
            narrowed_cast_identity(V::Shared(&wide_bits), Ty::UInt32, Ty::Int8).unwrap();
        let [upper] = bounds.as_slice() else {
            panic!("an unsigned input owes only the upper bound");
        };
        assert!(!upper.lower);
        let [bound] = upper.conditions.as_slice() else {
            panic!("a word-sized unsigned input has one comparison");
        };
        let (format, relation, [left, right]) = bound.producer_view().comparison().unwrap();
        assert_eq!((format, relation), (Ty::UInt64, CompareRelation::LessEqual));
        assert_eq!(left.uint64_constant(), Some(u64::from(u32::MAX)));
        assert_eq!(right.uint64_constant(), Some(i8::MAX as u64));

        for source in SOURCES {
            for destination in NARROW {
                if destination.format().contains(source.format()) {
                    let variable = KernelTerm::variable(
                        KernelType::Program(source.program_type()),
                        Variable(1),
                    );
                    assert!(
                        narrowed_cast_identity(V::Shared(&variable), source, destination).is_none()
                    );
                    continue;
                }
                let (lo, hi) = destination.format().bounds();
                let (lo, hi) = (i128::try_from(lo).unwrap(), i128::try_from(hi).unwrap());
                for value in samples(source) {
                    let term = constant(source, value).unwrap();
                    let (bounds, carrier) =
                        narrowed_cast_identity(V::Shared(&term), source, destination).unwrap();
                    let holds = bounds.iter().all(|bound| {
                        bound.conditions.iter().any(|condition| {
                            PureFactContext::decide_intrinsic_operand(condition.producer_view())
                                == Some(true)
                        })
                    });
                    let inside = (lo..=hi).contains(&value);
                    assert_eq!(holds, inside, "{source:?} -> {destination:?} at {value}");
                    if inside {
                        // The carrier is the operand's word, the widening of
                        // the in-range value.
                        assert_eq!(
                            PureFactContext::new()
                                .simplify_machine_operand_under_assumptions(
                                    V::Shared(&carrier),
                                    Ty::Int32
                                )
                                .operand_view()
                                .word32_constant(),
                            Some(value as i32 as u32),
                            "{source:?} -> {destination:?} at {value}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn a_narrowed_cast_is_its_operand_only_when_the_context_proves_the_range() {
        let _session = crate::kernel::VerificationSession::enter();
        let x = int32_variable(170_001);
        // The narrowing's widening is its word.
        let byte = narrowed_word(&x, Ty::UInt8);
        let is_x = int32_compare(CompareRelation::Equal, &byte, &x);
        let at_least_zero = int32_compare(CompareRelation::GreaterEqual, &x, &int32(0));
        let at_most_255 = int32_compare(CompareRelation::LessEqual, &x, &int32(255));
        let at_most_256 = int32_compare(CompareRelation::LessEqual, &x, &int32(256));
        let bounded = PureFactContext::new()
            .assume_condition_field(at_least_zero.clone(), true)
            .assume_condition_field(at_most_255, true);
        assert_eq!(
            bounded.decide_boolean_operand(is_x.producer_view()),
            Some(true)
        );
        // One bound short, or a bound one past the range, is not enough.
        let lower_only = PureFactContext::new().assume_condition_field(at_least_zero.clone(), true);
        assert_ne!(
            lower_only.decide_boolean_operand(is_x.producer_view()),
            Some(true)
        );
        let past = PureFactContext::new()
            .assume_condition_field(at_least_zero, true)
            .assume_condition_field(at_most_256, true);
        assert_ne!(
            past.decide_boolean_operand(is_x.producer_view()),
            Some(true)
        );
        // A known value outside the range converts to its residue.
        let wrapped = PureFactContext::new()
            .assume_condition_field(int32_compare(CompareRelation::Equal, &x, &int32(300)), true);
        assert_eq!(
            wrapped.decide_boolean_operand(
                int32_compare(CompareRelation::Equal, &byte, &int32(44)).producer_view()
            ),
            Some(true)
        );
        assert_eq!(
            wrapped.decide_boolean_operand(
                int32_compare(CompareRelation::Equal, &byte, &int32(300)).producer_view()
            ),
            Some(false)
        );
    }

    // An equality naming a conversion whose operand the context already
    // bounds also relates the name to the operand; an operand bounded only
    // past the range is not related, and a known constant folds.
    #[test]
    fn an_equality_with_an_in_range_conversion_relates_its_operand() {
        let _session = crate::kernel::VerificationSession::enter();
        let y = int32_variable(170_020);
        let result = int32_variable(170_021);
        // The narrowing's widening is its word.
        let byte = narrowed_word(&y, Ty::UInt8);
        let names_byte = int32_compare(CompareRelation::Equal, &result, &byte);
        let bounded = |upper: i32| {
            PureFactContext::new()
                .assume_condition_field(
                    int32_compare(CompareRelation::LessEqual, &int32(0), &y),
                    true,
                )
                .assume_condition_field(
                    int32_compare(CompareRelation::LessEqual, &y, &int32(upper)),
                    true,
                )
                .assume_condition_field(names_byte.clone(), true)
        };
        let same = int32_compare(CompareRelation::Equal, &result, &y);
        assert_eq!(
            bounded(255).decide_boolean_operand(same.producer_view()),
            Some(true)
        );
        assert_ne!(
            bounded(300).decide_boolean_operand(same.producer_view()),
            Some(true)
        );
        let known = PureFactContext::new()
            .assume_condition_field(int32_compare(CompareRelation::Equal, &y, &int32(44)), true)
            .assume_condition_field(names_byte.clone(), true);
        assert_eq!(
            known.decide_boolean_operand(same.producer_view()),
            Some(true)
        );
        assert_eq!(
            known.decide_boolean_operand(
                int32_compare(CompareRelation::Equal, &result, &int32(44)).producer_view()
            ),
            Some(true)
        );
        let wrapped = PureFactContext::new()
            .assume_condition_field(int32_compare(CompareRelation::Equal, &y, &int32(300)), true)
            .assume_condition_field(names_byte, true);
        assert_ne!(
            wrapped.decide_boolean_operand(same.producer_view()),
            Some(true)
        );
    }

    #[test]
    fn a_narrowed_cast_interval_moves_one_residue_class_or_covers_the_range() {
        let _session = crate::kernel::VerificationSession::enter();
        let x = int32_variable(170_002);
        let signed = x.checking_machine_cast(Ty::Int32, Ty::Int8);
        let within = |lower: i32, upper: i32| {
            PureFactContext::new()
                .assume_condition_field(
                    int32_compare(CompareRelation::GreaterEqual, &x, &int32(lower)),
                    true,
                )
                .assume_condition_field(
                    int32_compare(CompareRelation::LessEqual, &x, &int32(upper)),
                    true,
                )
        };
        let interval = |facts: &PureFactContext| facts.signed_interval_view(V::Shared(&signed));
        assert_eq!(interval(&within(128, 255)), Some((-128, -1)));
        assert_eq!(interval(&within(-20, 20)), Some((-20, 20)));
        assert_eq!(interval(&within(100, 200)), Some((-128, 127)));
        assert_eq!(interval(&PureFactContext::new()), Some((-128, 127)));
    }

    #[test]
    fn cited_bounds_reduce_a_narrowed_cast_and_missing_ones_do_not() {
        let _session = crate::kernel::VerificationSession::enter();
        let x = int32_variable(170_003);
        let short = narrowed_word(&x, Ty::Int16);
        let goal =
            Proposition::condition_is(int32_compare(CompareRelation::Equal, &short, &x), true);
        let guards = crate::kernel::proof::term_rewrite::TermRewrite::conditional_guards(&goal);
        let [lower, upper] = [
            (CompareRelation::GreaterEqual, -32768),
            (CompareRelation::LessEqual, 32767),
        ]
        .map(|(relation, bound)| {
            guards
                .iter()
                .find(|guard| {
                    guard.producer_view().comparison().is_some_and(
                        |(format, actual, [left, right])| {
                            format == Ty::Int32
                                && actual == relation
                                && left.same_predicate_operand(V::Shared(&x))
                                && right.word32_constant() == Some(bound as u32)
                        },
                    )
                })
                .cloned()
                .expect("a reported narrowing bound")
        });
        let rewrite = |conditions: &crate::kernel::ConditionFacts| {
            crate::kernel::proof::term_rewrite::TermRewrite::for_conditions(
                &std::collections::HashMap::new(),
            )
            .with_machine_citations(conditions)
            .proposition(&goal)
        };
        let one = crate::kernel::ConditionFacts::default().with_inserted(lower, true);
        let both = one.with_inserted(upper, true);
        assert_ne!(rewrite(&both), goal);
        assert_eq!(rewrite(&one), goal);
    }

    #[cfg(test)]
    mod scaling_tests {
        include!(
            "../../../scaling_tests/kernel/assumptions/condition_reasoning/narrowed_casts/tests.rs"
        );
    }
}
