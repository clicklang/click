//! A narrowing integer conversion denotes its operand inside the
//! destination's range.
//!
//! C converts an integer to a narrower type, or between the two signednesses
//! of one width, modulo 2^N (the generic `OldMachineTerm::Cast`; see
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
    value: &OldMachineTerm,
    source: Ty,
    destination: Ty,
) -> Option<(Vec<NarrowedCastBound>, OldMachineTerm)> {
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
    let word = |bound: i64| OldMachineTerm::constant(bound as i32 as u32);
    let written_bound = |format, relation, left: &OldMachineTerm, right: &OldMachineTerm| {
        StoredConditionTerm::written_machine_comparison(
            format,
            relation,
            [left, right].map(MachineOperandView::Old),
        )
    };
    // A constant operand keeps its comparison unfolded, so a checked
    // conversion that fails on it names the value and the endpoint rather
    // than `false`; a symbolic one keeps the established spelling.
    let constant = value.as_const().is_some()
        || value.int64_as_const().is_some()
        || value.uint64_as_const().is_some()
        || source.constant_from_term(value).is_some();
    let signed_ge = |v: &OldMachineTerm, b: i64| {
        if constant {
            written_bound(Ty::Int32, CompareRelation::GreaterEqual, v, &word(b))
        } else {
            StoredConditionTerm::signed_greater_equal(v.clone(), word(b))
        }
    };
    let signed_le = |v: &OldMachineTerm, b: i64| {
        if constant {
            written_bound(Ty::Int32, CompareRelation::LessEqual, v, &word(b))
        } else {
            StoredConditionTerm::signed_less_equal(v.clone(), word(b))
        }
    };
    let unsigned_le = |v: &OldMachineTerm, b: i64| match v.as_const() {
        Some(c) => written_bound(
            Ty::UInt64,
            CompareRelation::LessEqual,
            &OldMachineTerm::uint64_constant(u64::from(c)),
            &OldMachineTerm::uint64_constant(b as u64),
        ),
        None => StoredConditionTerm::unsigned_less_equal(v.clone(), word(b)),
    };
    let int64_ge = |v: &OldMachineTerm, b: i64| {
        if constant {
            written_bound(
                Ty::Int64,
                CompareRelation::GreaterEqual,
                v,
                &OldMachineTerm::int64_constant(b),
            )
        } else {
            crate::kernel::StoredConditionTerm::int64_signed_greater_equal(
                v.clone(),
                OldMachineTerm::int64_constant(b),
            )
        }
    };
    let int64_le = |v: &OldMachineTerm, b: i64| {
        if constant {
            written_bound(
                Ty::Int64,
                CompareRelation::LessEqual,
                v,
                &OldMachineTerm::int64_constant(b),
            )
        } else {
            crate::kernel::StoredConditionTerm::int64_signed_less_equal(
                v.clone(),
                OldMachineTerm::int64_constant(b),
            )
        }
    };
    let uint64_le = |v: &OldMachineTerm, b: i64| {
        if constant {
            written_bound(
                Ty::UInt64,
                CompareRelation::LessEqual,
                v,
                &OldMachineTerm::uint64_constant(b as u64),
            )
        } else {
            StoredConditionTerm::uint64_less_equal(
                v.clone(),
                OldMachineTerm::uint64_constant(b as u64),
            )
        }
    };
    // An 8- or 16-bit operand is native: its bounds and carrier read its
    // 32-bit widening, the word C's promotion gives it.
    let value = if source_bits < 32 {
        OldMachineTerm::machine_integer_cast(source, Ty::Int32, value.clone())
    } else {
        value.clone()
    };
    let (lower, upper, carrier) = match source {
        Ty::Int8 | Ty::Int16 | Ty::Int32 => (
            vec![signed_ge(&value, lo)],
            vec![signed_le(&value, hi)],
            value,
        ),
        // The word of a one- or two-byte unsigned value is its zero
        // extension, so the signed order reads the value itself.
        Ty::UInt8 | Ty::UInt16 => (
            Vec::new(),
            vec![signed_le(&value, hi), unsigned_le(&value, hi)],
            value,
        ),
        Ty::UInt32 => (Vec::new(), vec![unsigned_le(&value, hi)], value),
        Ty::Int64 => (
            vec![int64_ge(&value, lo)],
            vec![int64_le(&value, hi)],
            OldMachineTerm::uint32_from_64(value),
        ),
        Ty::UInt64 => (
            Vec::new(),
            vec![uint64_le(&value, hi)],
            OldMachineTerm::uint32_from_64(value),
        ),
        Ty::Int128 | Ty::UInt128 => return None,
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

impl PureFactContext {
    /// The 32-bit word the widening of a narrowing conversion,
    /// `widen(conv(v))` into `int32` or `uint32`, equals when the context
    /// decides every range condition of [`narrowed_cast_identity`]: the
    /// operand's own word. The narrowing itself is a value of its own width
    /// and has no other carrier; its widening is where C reads it as a word.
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
        let (bounds, carrier) = narrowed_cast_identity(value, *source, *destination)?;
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
    use crate::kernel::{MachineIntegerConstant, Variable};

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

    fn constant(ty: Ty, value: i128) -> Option<OldMachineTerm> {
        ty.constant_term(MachineIntegerConstant::from_signed(ty.format(), value)?)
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
        let wide_bits = OldMachineTerm::uint32_constant(u32::MAX);
        let (bounds, _) = narrowed_cast_identity(&wide_bits, Ty::UInt32, Ty::Int8).unwrap();
        let [upper] = bounds.as_slice() else {
            panic!("an unsigned input owes only the upper bound");
        };
        assert!(!upper.lower);
        let [bound] = upper.conditions.as_slice() else {
            panic!("a word-sized unsigned input has one comparison");
        };
        let (format, relation, [left, right]) = bound.producer_view().comparison().unwrap();
        assert_eq!((format, relation), (Ty::UInt64, CompareRelation::LessEqual));
        assert_eq!(
            left.written_predicate_operand().as_ref(),
            &OldMachineTerm::uint64_constant(u64::from(u32::MAX)),
        );
        assert_eq!(
            right.written_predicate_operand().as_ref(),
            &OldMachineTerm::uint64_constant(i8::MAX as u64),
        );
        assert!(bound.root().unwrap().cached_condition_output().is_none());

        for source in SOURCES {
            for destination in NARROW {
                if destination.format().contains(source.format()) {
                    assert!(
                        narrowed_cast_identity(
                            &OldMachineTerm::Variable(Variable(1)),
                            source,
                            destination
                        )
                        .is_none()
                    );
                    continue;
                }
                let (lo, hi) = destination.format().bounds();
                let (lo, hi) = (i128::try_from(lo).unwrap(), i128::try_from(hi).unwrap());
                for value in samples(source) {
                    let term = constant(source, value).unwrap();
                    let (bounds, carrier) =
                        narrowed_cast_identity(&term, source, destination).unwrap();
                    let holds = bounds.iter().all(|bound| {
                        bound.conditions.iter().any(|condition| {
                            PureFactContext::decide_intrinsic_operand(condition.producer_view())
                                == Some(true)
                        })
                    });
                    let inside = (lo..=hi).contains(&value);
                    assert_eq!(holds, inside, "{source:?} -> {destination:?} at {value}");
                    if inside {
                        let converted =
                            OldMachineTerm::machine_integer_cast(source, destination, term);
                        // The narrowing is native; its widening is the
                        // operand's word.
                        assert_eq!(
                            PureFactContext::new()
                                .simplify_bitvector_under_assumptions(&carrier)
                                .into_word32(),
                            OldMachineTerm::machine_integer_cast(
                                destination,
                                Ty::Int32,
                                converted.clone()
                            ),
                            "{source:?} -> {destination:?} at {value}"
                        );
                        assert_eq!(converted, constant(destination, value).unwrap());
                    }
                }
            }
        }
    }

    // One byte, one name: C's conversion of an unsigned byte to `signed
    // char` is the signed read of that byte, and converting the signed read
    // back is the byte itself.
    #[test]
    fn byte_conversions_are_the_one_byte_one_name_terms() {
        let _session = crate::kernel::VerificationSession::enter();
        let byte = OldMachineTerm::Variable(Variable(170_010));
        let signed = OldMachineTerm::machine_integer_cast(Ty::UInt8, Ty::Int8, byte.clone());
        assert_eq!(signed, OldMachineTerm::signed_byte(byte.clone()));
        assert_eq!(
            OldMachineTerm::machine_integer_cast(Ty::Int8, Ty::UInt8, signed),
            byte
        );
    }

    #[test]
    fn a_narrowed_cast_is_its_operand_only_when_the_context_proves_the_range() {
        let _session = crate::kernel::VerificationSession::enter();
        let x = OldMachineTerm::Variable(Variable(170_001));
        // The narrowing's widening is its word.
        let byte = OldMachineTerm::machine_integer_cast(
            Ty::UInt8,
            Ty::Int32,
            OldMachineTerm::machine_integer_cast(Ty::Int32, Ty::UInt8, x.clone()),
        );
        let is_x = StoredConditionTerm::int32_equal(byte.clone(), x.clone());
        let at_least_zero =
            StoredConditionTerm::signed_greater_equal(x.clone(), OldMachineTerm::constant(0));
        let at_most_255 =
            StoredConditionTerm::signed_less_equal(x.clone(), OldMachineTerm::constant(255));
        let at_most_256 =
            StoredConditionTerm::signed_less_equal(x.clone(), OldMachineTerm::constant(256));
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
        let wrapped = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::int32_equal(x.clone(), OldMachineTerm::constant(300)),
            true,
        );
        assert_eq!(
            wrapped.decide_boolean_operand(
                StoredConditionTerm::int32_equal(byte.clone(), OldMachineTerm::constant(44))
                    .producer_view()
            ),
            Some(true)
        );
        assert_eq!(
            wrapped.decide_boolean_operand(
                StoredConditionTerm::int32_equal(byte, OldMachineTerm::constant(300))
                    .producer_view()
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
        let y = OldMachineTerm::Variable(Variable(170_020));
        let result = OldMachineTerm::Variable(Variable(170_021));
        // The narrowing's widening is its word.
        let byte = OldMachineTerm::machine_integer_cast(
            Ty::UInt8,
            Ty::Int32,
            OldMachineTerm::machine_integer_cast(Ty::Int32, Ty::UInt8, y.clone()),
        );
        let bounded = |upper: u32| {
            PureFactContext::new()
                .assume_condition_field(
                    StoredConditionTerm::signed_less_equal(OldMachineTerm::constant(0), y.clone()),
                    true,
                )
                .assume_condition_field(
                    StoredConditionTerm::signed_less_equal(
                        y.clone(),
                        OldMachineTerm::constant(upper),
                    ),
                    true,
                )
                .assume_condition_field(
                    StoredConditionTerm::int32_equal(result.clone(), byte.clone()),
                    true,
                )
        };
        let same = StoredConditionTerm::int32_equal(result.clone(), y.clone());
        assert_eq!(
            bounded(255).decide_boolean_operand(same.producer_view()),
            Some(true)
        );
        assert_ne!(
            bounded(300).decide_boolean_operand(same.producer_view()),
            Some(true)
        );
        let known = PureFactContext::new()
            .assume_condition_field(
                StoredConditionTerm::int32_equal(y.clone(), OldMachineTerm::constant(44)),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::int32_equal(result.clone(), byte.clone()),
                true,
            );
        assert_eq!(
            known.decide_boolean_operand(same.producer_view()),
            Some(true)
        );
        assert_eq!(
            known.decide_boolean_operand(
                StoredConditionTerm::int32_equal(result.clone(), OldMachineTerm::constant(44))
                    .producer_view()
            ),
            Some(true)
        );
        let wrapped = PureFactContext::new()
            .assume_condition_field(
                StoredConditionTerm::int32_equal(y.clone(), OldMachineTerm::constant(300)),
                true,
            )
            .assume_condition_field(StoredConditionTerm::int32_equal(result.clone(), byte), true);
        assert_ne!(
            wrapped.decide_boolean_operand(same.producer_view()),
            Some(true)
        );
    }

    #[test]
    fn a_narrowed_cast_interval_moves_one_residue_class_or_covers_the_range() {
        let _session = crate::kernel::VerificationSession::enter();
        let x = OldMachineTerm::Variable(Variable(170_002));
        let signed = OldMachineTerm::machine_integer_cast(Ty::Int32, Ty::Int8, x.clone());
        let within = |lower: i32, upper: i32| {
            PureFactContext::new()
                .assume_condition_field(
                    StoredConditionTerm::signed_greater_equal(
                        x.clone(),
                        OldMachineTerm::constant(lower as u32),
                    ),
                    true,
                )
                .assume_condition_field(
                    StoredConditionTerm::signed_less_equal(
                        x.clone(),
                        OldMachineTerm::constant(upper as u32),
                    ),
                    true,
                )
        };
        assert_eq!(within(128, 255).signed_interval(&signed), Some((-128, -1)));
        assert_eq!(within(-20, 20).signed_interval(&signed), Some((-20, 20)));
        assert_eq!(within(100, 200).signed_interval(&signed), Some((-128, 127)));
        assert_eq!(
            PureFactContext::new().signed_interval(&signed),
            Some((-128, 127))
        );
    }

    #[test]
    fn cited_bounds_reduce_a_narrowed_cast_and_missing_ones_do_not() {
        let _session = crate::kernel::VerificationSession::enter();
        let x = OldMachineTerm::Variable(Variable(170_003));
        let short = OldMachineTerm::machine_integer_cast(
            Ty::Int16,
            Ty::Int32,
            OldMachineTerm::machine_integer_cast(Ty::Int32, Ty::Int16, x.clone()),
        );
        let goal =
            Proposition::condition_is(StoredConditionTerm::int32_equal(short, x.clone()), true);
        let lower = StoredConditionTerm::signed_greater_equal(
            x.clone(),
            OldMachineTerm::constant(-32768i32 as u32),
        );
        let upper =
            StoredConditionTerm::signed_less_equal(x.clone(), OldMachineTerm::constant(32767));
        let guards = crate::kernel::proof::term_rewrite::TermRewrite::conditional_guards(&goal);
        assert!(guards.contains(&lower) && guards.contains(&upper));
        let rewrite = |conditions: &std::collections::HashMap<OldConditionTerm, bool>| {
            crate::kernel::proof::term_rewrite::TermRewrite::for_conditions(conditions)
                .proposition(&goal)
        };
        let both = std::collections::HashMap::from([
            (lower.old_form().clone(), true),
            (upper.old_form().clone(), true),
        ]);
        assert_eq!(
            rewrite(&both),
            Proposition::condition_is(StoredConditionTerm::int32_equal(x.clone(), x.clone()), true)
        );
        let one = std::collections::HashMap::from([(lower.old_form().clone(), true)]);
        assert_eq!(rewrite(&one), goal);
    }

    #[cfg(test)]
    mod scaling_tests {
        include!(
            "../../../scaling_tests/kernel/assumptions/condition_reasoning/narrowed_casts/tests.rs"
        );
    }
}
