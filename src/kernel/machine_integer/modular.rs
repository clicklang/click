//! Modular equality: an `Integer` equality over `+`, `-`, `*` and negation
//! of observations of formats of one width `w` implies the word equality
//! modulo `2^w`. Reduction modulo `2^w` maps `to_integer(x)` to the bits
//! of `x` and respects the ring operations, so equal Integers have equal
//! wrapped words: `to_integer(a) - to_integer(b) == 0` implies the word
//! `a - b` is zero. Only this direction holds, and only for equality.

use super::{Operation, comparison, representation};
use crate::kernel::{
    BooleanOperandView, CompareRelation, IntegerComparisonOperator, IntegerNode, KernelTerm,
    KernelTermNode, MachineIntegerConstant, MachineIntegerType, MachineOperandView,
    SharedIntegerTerm, StoredConditionTerm,
};
use num_bigint::BigInt;

struct Residue {
    word: KernelTerm,
    written: Option<KernelTerm>,
    observed: bool,
}

impl Residue {
    fn view(&self) -> MachineOperandView<'_> {
        MachineOperandView::Shared(&self.word)
    }

    fn operation(
        modulus: MachineIntegerType,
        op: Operation,
        left: KernelTerm,
        right: KernelTerm,
        preserve_observation: bool,
    ) -> Option<KernelTerm> {
        let format = if preserve_observation {
            modulus
        } else {
            representation::operator_format(modulus)?
        };
        let operator = representation::machine_binary_op_of(op);
        if let Some(literal) = KernelTerm::literal_machine_binary(format, operator, &left, &right) {
            return Some(literal.with_machine_observation_type(modulus));
        }
        if MachineOperandView::Shared(&left)
            .written_literal()
            .is_some()
            && MachineOperandView::Shared(&right)
                .written_literal()
                .is_some()
        {
            let root = KernelTerm::machine_binary_folded(
                format,
                operator,
                [&left, &right].map(MachineOperandView::Shared),
            );
            return Some(root.with_machine_observation_type(modulus));
        }
        // Narrow native constructors fold literals only, unlike the word
        // comparison constructor (which also cancels x - x).
        let root = if preserve_observation
            || format.bits() < 32
            || format == MachineIntegerType::UInt128
        {
            KernelTerm::machine_binary_shared(format, operator, [left, right])
        } else if format == MachineIntegerType::UInt64 && op == Operation::Subtract && left == right
        {
            // The native uint64 constructor does not cancel identical words.
            KernelTerm::machine_binary_shared(format, operator, [left, right])
        } else {
            crate::kernel::proof::term_rewrite::TermRewrite::machine_binary_reading(
                format, operator, left, right,
            )
        };
        Some(root.with_machine_observation_type(modulus))
    }
}

fn equality_operands(
    condition: BooleanOperandView<'_>,
    value: bool,
) -> Option<[SharedIntegerTerm; 2]> {
    let (operator, operands) = comparison::written_integer_comparison(condition)?;
    matches!(
        (operator, value),
        (IntegerComparisonOperator::Equal, true) | (IntegerComparisonOperator::NotEqual, false)
    )
    .then_some(operands)
}

/// Reference spelling of the old 32-bit admission consequence, retained for
/// differential tests. Admission now registers the residue relation directly
/// in the graph. Explicit equality rewriting uses `rewrite_equality_at`.
#[cfg(test)]
pub(crate) fn wrapped_equality_of_integer_equality(
    condition: BooleanOperandView<'_>,
    value: bool,
) -> Option<StoredConditionTerm> {
    wrapped_equality_at(MachineIntegerType::UInt32, condition, value)
}

/// The additional spellings used to match the source and write the result.
/// They share the comparison's projection and its 64-node budget.
pub(crate) struct WrittenWords {
    source: Option<KernelTerm>,
    pub replacement: Option<(MachineIntegerType, KernelTerm)>,
}

impl WrittenWords {
    /// The operator selects the spelling. Its result may itself be
    /// observed at either signedness of the same width.
    pub(crate) fn source_for(
        &self,
        term: &KernelTerm,
        observation: MachineIntegerType,
    ) -> Option<&KernelTerm> {
        let source = self.source.as_ref()?;
        let KernelTermNode::MachineBinary { format, .. } = term.node() else {
            return None;
        };
        (format.width() == observation.width()
            && source.ty().machine_integer_type() == Some(*format))
        .then_some(source)
    }
}

/// The word equality modulo `2^w` that an Integer equality implies, where
/// `w` is the width of `modulus` and the equality is over observations of
/// formats of that width (`int32` and `uint32` for 32 bits), constants and
/// ring operations. `None` when the equality names no such observation, an
/// observation of another width, or `modulus` lacks ring operators. An 8- or 16-bit format's operations are native, of its own
/// width.
pub(crate) fn rewrite_equality_at(
    modulus: MachineIntegerType,
    condition: BooleanOperandView<'_>,
    value: bool,
) -> Option<(StoredConditionTerm, WrittenWords)> {
    use MachineIntegerType::{UInt32, UInt64};

    let [left, right] = equality_operands(condition, value)?;
    if representation::word_bits(modulus) != Some(modulus.bits()) {
        return None;
    }
    // Comparison carriers use int32 and uint64 operators. A native
    // uint32 or int64 operation also needs its own operator and children:
    // changing just the result's observation type cannot recover these.
    let carrier = representation::operator_format(modulus)?;
    let native = MachineIntegerType::new(carrier.width(), !carrier.is_signed());
    let mut projection = ResidueProjection { modulus, nodes: 0 };
    let spelling = matches!(modulus, UInt32 | UInt64).then_some(Spelling::Source(native));
    let left = projection.word(&left, spelling)?;
    let source = match left.word.node() {
        KernelTermNode::MachineBinary { format, .. } if *format == carrier => left.written.clone(),
        _ => None,
    };
    let replacement = (modulus == UInt32 || (modulus == UInt64 && source.is_some()))
        .then_some(Spelling::Replacement(modulus));
    let rhs = projection.word(&right, replacement)?;
    if !left.observed && !rhs.observed {
        return None;
    }
    let wrapped = comparison::condition_for_operand_views(
        modulus,
        CompareRelation::Equal,
        [left.view(), rhs.view()],
    );
    if wrapped.producer_view().constant().is_some() {
        return None;
    }
    // A signed source is only a pattern for existing operations. Compute
    // replacements in unsigned arithmetic, with explicit casts on the
    // leaves, so the rewrite never introduces a signed overflow obligation.
    let replacement = match right.node() {
        IntegerNode::Machine(machine) if modulus == UInt32 => {
            Some((machine.ty(), machine.producer().clone()))
        }
        _ if modulus == UInt32 && !rhs.observed => None,
        _ => rhs.written.map(|root| (modulus, root)),
    };
    Some((
        wrapped,
        WrittenWords {
            source,
            replacement,
        },
    ))
}

#[cfg(test)]
pub(crate) fn wrapped_equality_at(
    modulus: MachineIntegerType,
    condition: BooleanOperandView<'_>,
    value: bool,
) -> Option<StoredConditionTerm> {
    rewrite_equality_at(modulus, condition, value).map(|(condition, _)| condition)
}

#[derive(Clone, Copy)]
enum Spelling {
    Source(MachineIntegerType),
    Replacement(MachineIntegerType),
}

impl Spelling {
    fn format(self) -> MachineIntegerType {
        match self {
            Self::Source(format) | Self::Replacement(format) => format,
        }
    }
}

struct ResidueProjection {
    modulus: MachineIntegerType,
    nodes: usize,
}

impl ResidueProjection {
    fn constant(&self, constant: &BigInt, spelling: Option<Spelling>) -> Option<Residue> {
        let modulo = BigInt::from(1) << self.modulus.bits();
        let residue = ((constant % &modulo) + &modulo) % &modulo;
        let bits = MachineIntegerConstant::from_integer(self.modulus, &residue)?.bits();
        Some(Residue {
            word: KernelTerm::machine_word(self.modulus, bits),
            written: spelling.map(|s| KernelTerm::machine_word(s.format(), bits)),
            observed: false,
        })
    }

    fn word(&mut self, term: &SharedIntegerTerm, spelling: Option<Spelling>) -> Option<Residue> {
        crate::instrumentation::record_deterministic_work(1);
        self.nodes += 1;
        if self.nodes > 64 {
            return None;
        }
        let (op, left, right) = match term.node() {
            IntegerNode::Machine(machine) if machine.ty().bits() == self.modulus.bits() => {
                let root = machine.producer();
                let written = match spelling {
                    Some(Spelling::Source(ty)) if machine.ty() == ty => Some(root.clone()),
                    Some(Spelling::Replacement(ty)) if ty == MachineIntegerType::UInt32 => {
                        Some(root.checking_machine_cast_preserving_sign_pairs(machine.ty(), ty))
                    }
                    Some(Spelling::Replacement(ty)) => {
                        Some(root.checking_legacy_machine_conversion(machine.ty(), ty))
                    }
                    _ => None,
                };
                return Some(Residue {
                    // Wide operands retain their written signedness. An
                    // unsigned residue of a signed observation needs the
                    // actual conversion, including under another operator.
                    word: if self.modulus == MachineIntegerType::UInt128 && machine.ty().is_signed()
                    {
                        root.checking_machine_cast(machine.ty(), self.modulus)
                    } else {
                        root.with_machine_observation_type(self.modulus)
                    },
                    written,
                    observed: true,
                });
            }
            IntegerNode::Constant(constant) => return self.constant(constant, spelling),
            IntegerNode::Negate(inner) => (
                Operation::Subtract,
                self.constant(&BigInt::from(0), spelling)?,
                self.word(&inner, spelling)?,
            ),
            _ => {
                let (op, left, right) = Operation::of_shared(term)?;
                (
                    op,
                    self.word(&left, spelling)?,
                    self.word(&right, spelling)?,
                )
            }
        };
        Some(Residue {
            word: Residue::operation(self.modulus, op, left.word, right.word, false)?,
            written: match (spelling, left.written, right.written) {
                (Some(s), Some(a), Some(b)) => Residue::operation(s.format(), op, a, b, true),
                _ => None,
            },
            observed: left.observed || right.observed,
        })
    }
}

/// Whether the bounded 32-bit residue projection applies. Admission records
/// that consequence in the graph from the original Integer equality.
pub(crate) fn has_word_equality_projection(condition: BooleanOperandView<'_>, value: bool) -> bool {
    let Some([left, right]) = equality_operands(condition, value) else {
        return false;
    };
    let mut pending = vec![left, right];
    let (mut count, mut observed) = (0, false);
    while let Some(term) = pending.pop() {
        crate::instrumentation::record_deterministic_work(1);
        count += 1;
        if count > 64 {
            return false;
        }
        match term.node() {
            IntegerNode::Machine(machine) if machine.ty().bits() == 32 => observed = true,
            IntegerNode::Constant(_) => {}
            IntegerNode::Negate(inner) => pending.push(inner),
            _ => {
                let Some((_, left, right)) = Operation::of_shared(&term) else {
                    return false;
                };
                pending.push(right);
                pending.push(left);
            }
        }
    }
    observed
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::*;

    fn shared(ty: MachineIntegerType, depth: usize) -> IntegerTerm {
        let mut root =
            KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(1007100));
        for _ in 0..depth {
            root =
                KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Add, [root.clone(), root]);
        }
        IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(ty, root).unwrap())
    }

    #[test]
    fn projection_preserves_width_orientation_and_polarity() {
        use crate::kernel::test_terms as terms;
        use MachineIntegerType as T;
        let _session = VerificationSession::enter();
        for ty in [
            T::Int8,
            T::UInt8,
            T::Int16,
            T::UInt16,
            T::Int32,
            T::UInt32,
            T::Int64,
            T::UInt64,
        ] {
            let format = if ty == T::UInt32 { T::Int32 } else { ty };
            let var = |id| terms::machine_variable(ty, Variable(id));
            let half = terms::machine_binary(ty, MachineBinaryOp::Add, var(1007100), var(1007100));
            let a = terms::machine_binary(ty, MachineBinaryOp::Add, half.clone(), half.clone());
            let observe = |root| {
                IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(ty, root).unwrap())
            };
            let literal = |bits| KernelTerm::machine_word(ty, bits);
            let binary = |op, left: KernelTerm, right: KernelTerm| {
                let child = |term: KernelTerm| {
                    if ty == T::UInt32
                        && let Some(bits) = MachineOperandView::Shared(&term).written_word32()
                    {
                        return terms::int32_literal(bits);
                    }
                    term.with_machine_observation_type(format)
                };
                terms::machine_binary(format, op, child(left), child(right))
                    .with_machine_observation_type(ty)
            };
            for (operation, op) in [
                (Operation::Add, MachineBinaryOp::Add),
                (Operation::Subtract, MachineBinaryOp::Subtract),
                (Operation::Multiply, MachineBinaryOp::Multiply),
            ] {
                for (right, operand) in [
                    (IntegerTerm::constant_i64(-3), literal(ty.mask() - 2)),
                    (observe(half.clone()), half.clone()),
                    (observe(a.clone()), a.clone()),
                    {
                        let b = terms::machine_if(
                            &StoredConditionTerm::variable(Variable(1007101)),
                            var(1007102),
                            var(1007103),
                        );
                        (observe(b.clone()), b)
                    },
                ] {
                    let negative_constant = matches!(right, IntegerTerm::Constant(_));
                    let expr = operation.exact(observe(a.clone()), right);
                    let cancels = op == MachineBinaryOp::Subtract
                        && a == operand
                        && matches!(format, T::Int32 | T::Int64);
                    // Only the signed word32 sum has the operator spelling needed
                    // for (half + half) - half to cancel.
                    let sum =
                        if ty == T::Int32 && op == MachineBinaryOp::Subtract && operand == half {
                            half.clone()
                        } else {
                            binary(op, a.clone(), operand.clone())
                        };
                    for negated in [false, true] {
                        let expression = if negated {
                            IntegerTerm::Negate(expr.clone().into())
                        } else {
                            expr.clone()
                        };
                        let result = if negated {
                            binary(MachineBinaryOp::Subtract, literal(0), sum.clone())
                        } else {
                            sum.clone()
                        };
                        for reversed in [false, true] {
                            for n in [-1, 1] {
                                let other = IntegerTerm::constant_i64(n);
                                let bits = literal(if n < 0 { ty.mask() } else { 1 });
                                let (left, right, roots) = if reversed {
                                    (other, expression.clone(), [&bits, &result])
                                } else {
                                    (expression.clone(), other, [&result, &bits])
                                };
                                let refused =
                                    cancels || (ty.is_signed() && (negative_constant || n < 0));
                                let expected = (!refused).then(|| {
                                    comparison::condition_for_operand_views(
                                        ty,
                                        CompareRelation::Equal,
                                        roots.map(MachineOperandView::Shared),
                                    )
                                });
                                for (operator, truth) in [
                                    (IntegerComparisonOperator::Equal, true),
                                    (IntegerComparisonOperator::NotEqual, false),
                                ] {
                                    let condition =
                                        operator.written(left.clone().into(), right.clone().into());
                                    let before = KernelTermExport::machine_export_count();
                                    let actual =
                                        wrapped_equality_at(ty, condition.producer_view(), truth);
                                    assert_eq!(KernelTermExport::machine_export_count(), before);
                                    assert_eq!(
                                        actual, expected,
                                        "{ty:?} {op:?} {negated} {reversed} {n} {operand:?}"
                                    );
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    #[test]
    fn projection_preserves_refusals_and_outer_node_budget() {
        let _session = VerificationSession::enter();
        use MachineIntegerType as T;
        let source = shared(T::Int32, 3);
        let condition = IntegerComparisonOperator::Equal
            .written(source.clone().into(), IntegerTerm::constant_i64(0).into());
        let before = KernelTermExport::machine_export_count();
        assert!(wrapped_equality_at(T::UInt32, condition.producer_view(), false).is_none());
        for ty in [T::UInt8, T::UInt16, T::UInt64, T::UInt128, T::Int128] {
            assert!(wrapped_equality_at(ty, condition.producer_view(), true).is_none());
        }
        let constants = IntegerComparisonOperator::Equal.written(
            IntegerTerm::constant_i64(1).into(),
            IntegerTerm::constant_i64(2).into(),
        );
        assert!(wrapped_equality_at(T::UInt32, constants.producer_view(), true).is_none());
        let mut term = source;
        // 62 negations + observation + right constant = 64 outer nodes.
        for _ in 0..62 {
            term = IntegerTerm::Negate(term.into());
        }
        let at_limit = IntegerComparisonOperator::Equal
            .written(term.clone().into(), IntegerTerm::constant_i64(0).into());
        assert!(wrapped_equality_at(T::UInt32, at_limit.producer_view(), true).is_some());
        let over_limit = IntegerComparisonOperator::Equal.written(
            IntegerTerm::Negate(term.into()).into(),
            IntegerTerm::constant_i64(0).into(),
        );
        assert!(wrapped_equality_at(T::UInt32, over_limit.producer_view(), true).is_none());
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }

    mod scaling_tests {
        use super::*;
        include!("../../scaling_tests/kernel/machine_integer/modular.rs");
    }
}
