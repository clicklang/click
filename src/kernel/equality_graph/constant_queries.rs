//! Constant discovery uses shared class annotations. Contextual arithmetic
//! retains selected exact source premises when implicit consulted premises are requested.
use super::*;
use crate::kernel::OldMachineTerm;
use crate::kernel::assumptions::record_implicit_consulted_premises;
use crate::kernel::{MachineCastSpelling as Cast, MachineOperandView as V, PureFactContext};
use std::collections::{BTreeMap, BTreeSet};

// Completed misses are stable only within the fact context and logical-read
// generation. Evidence capture has a separate namespace: a graph annotation
// may know a value whose explicit source path has not been selected.
thread_local! {
    static SHARED_WIDE_CONSTANT_MISSES: std::cell::RefCell<std::collections::HashSet<(u64, u64, bool)>> = Default::default();
}

impl EqualityGraph {
    pub(in crate::kernel) fn clear_constant_query_memos() {
        SHARED_WIDE_CONSTANT_MISSES.with(|memo| memo.borrow_mut().clear());
    }
}

/// One evaluated term within a single `wide_constant` query.
#[derive(Clone, Copy)]
struct LocalConstant {
    value: Option<u64>,
    /// The miss depended on a cycle cut or the recursion bound.
    incomplete: bool,
}

impl EqualityGraph {
    /// The constant `term` takes in `context`'s equalities, if one is found.
    ///
    /// Each query starts from an empty active set and local memo, so its
    /// answer is a function of the context and the term alone. A cycle cut
    /// or the recursion bound inside it makes the misses of the terms on that
    /// path path-dependent within the query, so those are counted in the
    /// query's own `cuts` and kept out of the shared miss memo. They are not
    /// noted as incomplete reasoning outside the query: the query's own
    /// answer does not depend on its caller's path, and noting them would
    /// keep every enclosing memo from recording a refusal that recomputing
    /// returns again. Incompleteness noted by reasoning the query calls
    /// still propagates.
    pub(in crate::kernel) fn wide_constant(
        &self,
        context: &PureFactContext,
        term: V<'_>,
    ) -> Option<u64> {
        fn evaluate(
            context: &PureFactContext,
            term: V<'_>,
            active: &mut BTreeSet<(bool, u64)>,
            memo: &mut BTreeMap<(bool, u64), LocalConstant>,
            cuts: &mut u64,
        ) -> Option<u64> {
            let epoch = crate::kernel::assumptions::incomplete_reasoning_epoch();
            let cuts_before = *cuts;
            if !crate::kernel::assumptions::implicit_consulted_premises_capturing()
                && let Some(value) = context.equality_graph.uint64_constant_view(term)
            {
                return Some(value);
            }
            let miss_key = match term {
                V::Shared(term) => crate::kernel::assumptions::ambient_assumptions_memo_id(context)
                    .map(|id| {
                        (
                            id,
                            term.id(),
                            crate::kernel::assumptions::implicit_consulted_premises_capturing(),
                        )
                    }),
                V::Old(_) => None,
            };
            if miss_key.is_some_and(|key| {
                SHARED_WIDE_CONSTANT_MISSES.with(|memo| memo.borrow().contains(&key))
            }) {
                return None;
            }
            let identity = match term {
                V::Old(term) => (false, term as *const OldMachineTerm as usize as u64),
                V::Shared(term) => (true, term.id()),
            };
            if let Some(memoized) = memo.get(&identity) {
                // A miss that a cycle cut produced is a miss only on the path
                // that cut it. Reading it again repeats that incompleteness,
                // so the reader's own miss is not recorded as complete either.
                // The cut is this query's own, counted in `cuts`.
                if memoized.incomplete {
                    *cuts += 1;
                }
                return memoized.value;
            }
            // Preserve the existing contextual evaluator's bounded recursion.
            // The cut is local to this query: see `wide_constant`.
            if active.len() >= 128 || !active.insert(identity) {
                *cuts += 1;
                return None;
            }
            crate::instrumentation::record_deterministic_work(1);
            let mut value = match term.written_literal_bits() {
                Some((MachineIntegerType::Int64 | MachineIntegerType::UInt64, bits)) => {
                    Some(bits as u64)
                }
                _ => None,
            };
            if let Some((format, op, [left, right])) = term.binary()
                && (matches!(
                    format,
                    MachineIntegerType::Int64 | MachineIntegerType::UInt64
                ) && matches!(
                    op,
                    MachineBinaryOp::Add
                        | MachineBinaryOp::Subtract
                        | MachineBinaryOp::Multiply
                        | MachineBinaryOp::Divide
                        | MachineBinaryOp::Remainder
                ) || format == MachineIntegerType::UInt64
                    && matches!(
                        op,
                        MachineBinaryOp::BitwiseAnd
                            | MachineBinaryOp::BitwiseOr
                            | MachineBinaryOp::BitwiseXor
                            | MachineBinaryOp::ShiftLeft
                            | MachineBinaryOp::ShiftRight
                    ))
            {
                use MachineBinaryOp as Op;
                let operands = if format == MachineIntegerType::UInt64
                    && matches!(op, Op::ShiftLeft | Op::ShiftRight)
                {
                    let count = context
                        .known_signed_constant_after_normalization_view(right)
                        .map(|a| u64::from(a as u32))
                        .or_else(|| evaluate(context, right, active, memo, cuts));
                    evaluate(context, left, active, memo, cuts).zip(count)
                } else {
                    evaluate(context, left, active, memo, cuts)
                        .zip(evaluate(context, right, active, memo, cuts))
                };
                value = operands.and_then(|(a, b)| {
                    if format == MachineIntegerType::Int64 {
                        let (a, b) = (a as i64, b as i64);
                        return match op {
                            Op::Add => a.checked_add(b),
                            Op::Subtract => a.checked_sub(b),
                            Op::Multiply => a.checked_mul(b),
                            Op::Divide => a.checked_div(b),
                            Op::Remainder => a.checked_rem(b),
                            _ => None,
                        }
                        .map(|value| value as u64);
                    }
                    if format != MachineIntegerType::UInt64 {
                        return None;
                    }
                    Some(match op {
                        Op::Add => a.wrapping_add(b),
                        Op::Subtract => a.wrapping_sub(b),
                        Op::Multiply => a.wrapping_mul(b),
                        Op::Divide if b != 0 => a / b,
                        Op::Remainder if b != 0 => a % b,
                        Op::BitwiseAnd => a & b,
                        Op::BitwiseOr => a | b,
                        Op::BitwiseXor => a ^ b,
                        Op::ShiftLeft if b < 64 => a.wrapping_shl(b as u32),
                        Op::ShiftRight if b < 64 => a >> b,
                        _ => return None,
                    })
                });
            } else if let Some((encoding, _, _, inner)) = term.cast() {
                value = match encoding {
                    Cast::Int64From32 | Cast::UInt64FromInt32 => context
                        .known_signed_constant_after_normalization_view(inner)
                        .map(|a| a as i32 as i64 as u64),
                    Cast::Int64FromUInt32 | Cast::UInt64From32 => context
                        .known_signed_constant_after_normalization_view(inner)
                        .map(|a| u64::from(a as u32)),
                    Cast::UInt64FromInt64 => evaluate(context, inner, active, memo, cuts),
                    Cast::UInt32From64 => {
                        evaluate(context, inner, active, memo, cuts).map(|a| u64::from(a as u32))
                    }
                    Cast::Generic => None,
                };
            } else if let Some((MachineIntegerType::UInt64, MachineUnaryOp::BitwiseNot, inner)) =
                term.unary()
            {
                value = evaluate(context, inner, active, memo, cuts).map(|a| !a);
            }
            if value.is_none() {
                for (equal, source) in context.equality_graph.wide_constant_neighbors(term) {
                    value = evaluate(context, equal, active, memo, cuts);
                    if value.is_some() {
                        record_implicit_consulted_premises(context, source);
                        break;
                    }
                }
            }
            active.remove(&identity);
            let incomplete = value.is_none()
                && (epoch != crate::kernel::assumptions::incomplete_reasoning_epoch()
                    || *cuts != cuts_before);
            memo.insert(identity, LocalConstant { value, incomplete });
            if value.is_none()
                && !incomplete
                && let Some(key) = miss_key
            {
                SHARED_WIDE_CONSTANT_MISSES.with(|memo| {
                    let mut memo = memo.borrow_mut();
                    // Match the bounded lifetime of ordinary decision memos.
                    if memo.len() >= 500_000 {
                        memo.clear();
                    }
                    memo.insert(key);
                });
            }
            value
        }
        let _scope = crate::kernel::assumptions::PureFactContextIdScope::enter(context);
        evaluate(
            context,
            term,
            &mut BTreeSet::new(),
            &mut BTreeMap::new(),
            &mut 0,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::Proposition;
    use crate::kernel::assumptions::{
        capture_implicit_consulted_premises, collect_consulted_premises,
    };
    use crate::kernel::{
        IntegerTerm, KernelTerm, KernelTermImport, KernelType, SharedMachineIntegerTerm,
    };

    #[test]
    fn shared_wide_constants_keep_exact_sources_and_branch_scope() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::UInt64;
        let var = |id| KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(id));
        let root =
            KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Add, [var(995871), var(995871)]);
        let operand = SharedMachineIntegerTerm::from_shared(ty, root.clone()).unwrap();
        let alias = SharedMachineIntegerTerm::from_shared(ty, var(995872)).unwrap();
        let source = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal.condition(
                IntegerTerm::Machine(operand.clone()),
                IntegerTerm::Machine(alias.clone()),
            ),
            true,
        );
        let literal = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal
                .condition(IntegerTerm::Machine(alias), IntegerTerm::constant(7.into())),
            true,
        );
        let parent = PureFactContext::new().assume_proposition(source.clone());
        let child = parent.clone().assume_proposition(literal.clone());
        let query = SharedMachineIntegerTerm::from_shared(
            ty,
            KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Add, [root.clone(), root]),
        )
        .unwrap();
        let read = |context: &PureFactContext| {
            capture_implicit_consulted_premises(|| {
                context.wide_constant_from_equalities_view(query.operand_view())
            })
        };
        assert_eq!(
            parent.wide_constant_from_equalities_view(query.operand_view()),
            None
        );
        assert_eq!(
            child.wide_constant_from_equalities_view(query.operand_view()),
            Some(14)
        );
        assert_eq!(read(&parent), None);
        let (value, premises) = collect_consulted_premises(|| read(&child));
        assert_eq!(value, Some(14));
        assert!(premises.contains(&source));
        assert!(premises.contains(&literal));
        assert_eq!(read(&parent), None);
        assert!(!query.has_boxed_operand());
        assert!(!operand.has_boxed_operand());
    }

    #[test]
    fn wide_source_index_keeps_a_written_endpoint_when_canonicalization_changes_it() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let written = OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            from: format,
            to: format,
            value: Box::new(OldMachineTerm::var(Variable(995879))),
        };
        assert_ne!(crate::kernel::canonical_term(&written), written);
        let operand = SharedMachineIntegerTerm::from_shared(
            format,
            KernelTermImport::default()
                .machine_arithmetic(format, &written)
                .unwrap(),
        )
        .unwrap();
        let source = Proposition::condition_is(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int64,
                CompareRelation::Equal,
                [
                    crate::kernel::MachineOperandView::Old(&written),
                    crate::kernel::MachineOperandView::Old(&OldMachineTerm::uint64_constant(7)),
                ],
            ),
            true,
        );
        let context = PureFactContext::new().assume_proposition(source.clone());
        let (value, sources) = collect_consulted_premises(|| {
            capture_implicit_consulted_premises(|| {
                context.wide_constant_from_equalities_view(operand.operand_view())
            })
        });
        assert_eq!(value, Some(7));
        assert!(sources.contains(&source));
        assert!(!operand.has_boxed_operand());
    }

    #[test]
    fn shared_wide_casts_preserve_sign_extension_and_low_words() {
        let _session = crate::kernel::VerificationSession::enter();
        use MachineIntegerType as Ty;
        for (ty, written, expected) in [
            (
                Ty::Int64,
                OldMachineTerm::legacy_cast(
                    MachineCastSpelling::Int64From32,
                    Box::new(OldMachineTerm::constant(u32::MAX)),
                ),
                u64::MAX,
            ),
            (
                Ty::UInt64,
                OldMachineTerm::legacy_cast(
                    MachineCastSpelling::UInt64FromInt32,
                    Box::new(OldMachineTerm::constant(u32::MAX)),
                ),
                u64::MAX,
            ),
            (
                Ty::Int64,
                OldMachineTerm::legacy_cast(
                    MachineCastSpelling::Int64FromUInt32,
                    Box::new(OldMachineTerm::uint32_constant(u32::MAX)),
                ),
                u32::MAX as u64,
            ),
            (
                Ty::UInt64,
                OldMachineTerm::legacy_cast(
                    MachineCastSpelling::UInt64From32,
                    Box::new(OldMachineTerm::uint32_constant(u32::MAX)),
                ),
                u32::MAX as u64,
            ),
            (
                Ty::UInt64,
                OldMachineTerm::legacy_cast(
                    MachineCastSpelling::UInt64FromInt64,
                    Box::new(OldMachineTerm::int64_constant(-3)),
                ),
                (-3i64) as u64,
            ),
            (
                Ty::UInt32,
                OldMachineTerm::legacy_cast(
                    MachineCastSpelling::UInt32From64,
                    Box::new(OldMachineTerm::uint64_constant(0x1234567887654321)),
                ),
                0x87654321,
            ),
        ] {
            let shared = SharedMachineIntegerTerm::from_shared(
                ty,
                KernelTermImport::default()
                    .machine_arithmetic(ty, &written)
                    .unwrap(),
            )
            .unwrap();
            let context = PureFactContext::new();
            assert_eq!(
                capture_implicit_consulted_premises(
                    || context.wide_constant_from_equalities_view(shared.operand_view())
                ),
                Some(expected)
            );
            assert_eq!(
                capture_implicit_consulted_premises(|| context.wide_constant_from_equalities_view(
                    crate::kernel::MachineOperandView::Old(&written)
                )),
                Some(expected)
            );
            assert!(!shared.has_boxed_operand());
        }
    }

    #[test]
    fn shared_wide_constant_operations_preserve_partial_and_wrapping_results() {
        let _session = crate::kernel::VerificationSession::enter();
        let context = PureFactContext::new();
        use MachineBinaryOp as Op;
        use MachineIntegerType as Ty;
        for (ty, op, a, b, expected) in [
            (Ty::Int64, Op::Add, i64::MAX as u64, 1, None),
            (Ty::UInt64, Op::Add, u64::MAX, 1, Some(0)),
            (Ty::Int64, Op::Divide, i64::MIN as u64, u64::MAX, None),
            (Ty::UInt64, Op::Divide, 9, 0, None),
            (Ty::UInt64, Op::ShiftLeft, 1, 64, None),
            (Ty::UInt64, Op::ShiftLeft, 1, 63, Some(1 << 63)),
            (Ty::Int64, Op::Remainder, (-9i64) as u64, 4, Some(u64::MAX)),
            (Ty::UInt64, Op::BitwiseXor, 5, 3, Some(6)),
        ] {
            let literal = |value| {
                if ty == Ty::Int64 {
                    OldMachineTerm::int64_constant(value as i64)
                } else {
                    OldMachineTerm::uint64_constant(value)
                }
            };
            let written = OldMachineTerm::written_binary(ty, op, literal(a), literal(b));
            let shared = SharedMachineIntegerTerm::from_shared(
                ty,
                KernelTermImport::default()
                    .machine_arithmetic(ty, &written)
                    .unwrap(),
            )
            .unwrap();
            let actual = capture_implicit_consulted_premises(|| {
                context.wide_constant_from_equalities_view(shared.operand_view())
            });
            assert_eq!(actual, expected, "{ty:?} {op:?}");
            assert!(!shared.has_boxed_operand());
            assert_eq!(
                capture_implicit_consulted_premises(|| context.wide_constant_from_equalities_view(
                    crate::kernel::MachineOperandView::Old(&written)
                )),
                expected
            );
        }
    }

    #[test]
    fn a_cycle_cut_miss_does_not_become_a_recorded_miss_for_a_later_query() {
        use crate::kernel::{
            CompareRelation, MachineOperandView, Proposition, StoredConditionTerm, Variable,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::UInt64;
        let p = OldMachineTerm::var(Variable(995_901));
        let m = OldMachineTerm::var(Variable(995_902));
        let one = OldMachineTerm::uint64_constant(1);
        let equal = |left: &OldMachineTerm, right: &OldMachineTerm| {
            Proposition::condition_is(
                StoredConditionTerm::written_machine_comparison(
                    ty,
                    CompareRelation::Equal,
                    [left, right].map(MachineOperandView::Old),
                ),
                true,
            )
        };
        // p and m define each other; only p has a literal.
        let facts = [
            equal(&p, &OldMachineTerm::add_at(ty, m.clone(), one.clone())),
            equal(&m, &OldMachineTerm::subtract_at(ty, p.clone(), one.clone())),
            equal(&p, &OldMachineTerm::uint64_constant(3)),
        ];
        let context = || {
            facts
                .iter()
                .cloned()
                .fold(PureFactContext::new(), PureFactContext::assume_proposition)
        };
        let doubled =
            OldMachineTerm::multiply_at(ty, m.clone(), OldMachineTerm::uint64_constant(2));
        let query = OldMachineTerm::add_at(ty, doubled.clone(), one);
        EqualityGraph::clear_constant_query_memos();
        assert_eq!(
            context()
                .wide_constant_from_equalities_view(crate::kernel::MachineOperandView::Old(&query)),
            Some(5)
        );
        EqualityGraph::clear_constant_query_memos();
        // Evaluating p first reaches m through p's own definition, where the
        // cycle back to p is cut; m's miss there is specific to that path.
        let facts_context = context();
        facts_context.wide_constant_from_equalities_view(crate::kernel::MachineOperandView::Old(
            &OldMachineTerm::add_at(ty, p, doubled),
        ));
        assert_eq!(
            facts_context
                .wide_constant_from_equalities_view(crate::kernel::MachineOperandView::Old(&query)),
            Some(5)
        );
        assert_eq!(
            context()
                .wide_constant_from_equalities_view(crate::kernel::MachineOperandView::Old(&query)),
            Some(5)
        );
    }

    /// A cycle cut inside one query is that query's own: it keeps the cut
    /// term's miss out of the shared memo, but the query's answer depends on
    /// the context and term alone, so enclosing memos may still record a
    /// refusal built on it.
    #[test]
    fn a_cycle_cut_inside_a_query_is_not_incomplete_reasoning_outside_it() {
        use crate::kernel::{
            CompareRelation, MachineOperandView, Proposition, StoredConditionTerm, Variable,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::UInt64;
        let p = OldMachineTerm::var(Variable(995_911));
        let m = OldMachineTerm::var(Variable(995_912));
        let one = OldMachineTerm::uint64_constant(1);
        let equal = |left: &OldMachineTerm, right: &OldMachineTerm| {
            Proposition::condition_is(
                StoredConditionTerm::written_machine_comparison(
                    ty,
                    CompareRelation::Equal,
                    [left, right].map(MachineOperandView::Old),
                ),
                true,
            )
        };
        // p and m define each other and neither has a literal: every
        // evaluation of p cuts the cycle back to p.
        let context = [
            equal(&p, &OldMachineTerm::add_at(ty, m.clone(), one.clone())),
            equal(&m, &OldMachineTerm::subtract_at(ty, p.clone(), one)),
        ]
        .into_iter()
        .fold(PureFactContext::new(), PureFactContext::assume_proposition);
        let query = OldMachineTerm::add_at(
            ty,
            p,
            OldMachineTerm::multiply_at(ty, m, OldMachineTerm::uint64_constant(2)),
        );
        EqualityGraph::clear_constant_query_memos();
        let epoch = crate::kernel::assumptions::incomplete_reasoning_epoch();
        assert_eq!(
            context
                .wide_constant_from_equalities_view(crate::kernel::MachineOperandView::Old(&query)),
            None
        );
        assert_eq!(
            crate::kernel::assumptions::incomplete_reasoning_epoch(),
            epoch,
            "a query's own cycle cut must not reach enclosing memos"
        );
        assert_eq!(
            context
                .wide_constant_from_equalities_view(crate::kernel::MachineOperandView::Old(&query)),
            None
        );
    }
}

#[cfg(test)]
mod scaling_tests {
    use crate::kernel::assumptions::{
        capture_implicit_consulted_premises, collect_consulted_premises,
    };
    use crate::kernel::{IntegerTerm, KernelTerm, KernelType, SharedMachineIntegerTerm};
    include!("../../scaling_tests/kernel/equality_graph/constant_queries.rs");
}
