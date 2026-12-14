//! Modular equality: an `Integer` equality over `+`, `-`, `*` and negation
//! of observations of formats of one width `w` implies the word equality
//! modulo `2^w`. Reduction modulo `2^w` maps `to_integer(x)` to the bits
//! of `x` and respects the ring operations, so equal Integers have equal
//! wrapped words: `to_integer(a) - to_integer(b) == 0` implies the word
//! `a - b` is zero. Only this direction holds, and only for equality.

use super::{Operation, comparison, representation};
use crate::kernel::{
    BooleanOperandView, CompareRelation, IntegerComparisonOperator, IntegerNode, KernelTerm,
    MachineIntegerConstant, MachineIntegerType, MachineOperandView, SharedIntegerTerm,
    StoredConditionTerm,
};
use num_bigint::BigInt;

struct Residue(KernelTerm);

impl Residue {
    fn view(&self) -> MachineOperandView<'_> {
        MachineOperandView::Shared(&self.0)
    }

    fn operation(
        modulus: MachineIntegerType,
        op: Operation,
        left: Self,
        right: Self,
        preserve_observation: bool,
    ) -> Option<Self> {
        let format = if preserve_observation {
            // The proof spells the residue as unsigned arithmetic. The
            // comparison's bit-pattern carrier uses signed 32-bit nodes.
            modulus
        } else {
            representation::operator_format(modulus)?
        };
        let (Self(left), Self(right)) = (left, right);
        let operator = representation::machine_binary_op_of(op);
        if let Some(literal) = KernelTerm::literal_machine_binary(format, operator, &left, &right) {
            return Some(Self(literal.with_machine_observation_type(modulus)));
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
            return Some(Self(root.with_machine_observation_type(modulus)));
        }
        // Narrow native constructors fold literals only, unlike the word
        // comparison constructor (which also cancels x - x).
        let root = if preserve_observation || format.format().bits() < 32 {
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
        Some(Self(root.with_machine_observation_type(modulus)))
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
/// in the graph; explicit equality rewriting still uses `wrapped_equality_at`.
#[cfg(test)]
pub(crate) fn wrapped_equality_of_integer_equality(
    condition: BooleanOperandView<'_>,
    value: bool,
) -> Option<StoredConditionTerm> {
    wrapped_equality_at(MachineIntegerType::UInt32, condition, value)
}

/// The word equality modulo `2^w` that an Integer equality implies, where
/// `w` is the width of `modulus` and the equality is over observations of
/// formats of that width (`int32` and `uint32` for 32 bits), constants and
/// ring operations. `None` when the equality names no such observation, an
/// observation of another width, or `modulus` is a 128-bit format, which has
/// no operations. An 8- or 16-bit format's operations are native, of its own
/// width.
pub(crate) fn wrapped_equality_at(
    modulus: MachineIntegerType,
    condition: BooleanOperandView<'_>,
    value: bool,
) -> Option<StoredConditionTerm> {
    let [left, right] = equality_operands(condition, value)?;
    // The operations reduce modulo their format's width; a 128-bit format
    // has none.
    let width = modulus.format().bits();
    if representation::word_bits(modulus) != Some(width) {
        return None;
    }
    let mut projection = ResidueProjection::new(modulus, false);
    let left = projection.word(&left)?;
    let right = projection.word(&right)?;
    let wrapped = comparison::condition_for_operand_views(
        modulus,
        CompareRelation::Equal,
        [left.view(), right.view()],
    );
    (projection.observed && wrapped.producer_view().constant().is_none()).then_some(wrapped)
}

/// The written replacement for an admitted 32-bit residue equality. A
/// machine observation keeps its original format. An Integer expression is
/// computed modulo 2^32 by converting its leaves before unsigned arithmetic.
pub(crate) fn word32_rewrite_replacement(
    condition: BooleanOperandView<'_>,
    value: bool,
) -> Option<(MachineIntegerType, KernelTerm)> {
    let [_, right] = equality_operands(condition, value)?;
    let format = MachineIntegerType::UInt32;
    if let IntegerNode::Machine(machine) = right.node() {
        return Some((machine.ty(), machine.producer_root().into_owned()));
    }
    let mut projection = ResidueProjection::new(format, true);
    let Residue(root) = projection.word(&right)?;
    projection.observed.then_some((format, root))
}

struct ResidueProjection {
    modulus: MachineIntegerType,
    nodes: usize,
    observed: bool,
    preserve_observation: bool,
}

impl ResidueProjection {
    fn new(modulus: MachineIntegerType, preserve_observation: bool) -> Self {
        Self {
            modulus,
            nodes: 0,
            observed: false,
            preserve_observation,
        }
    }

    fn constant(&self, constant: &BigInt) -> Option<Residue> {
        let modulo = BigInt::from(1) << self.modulus.format().bits();
        let residue = ((constant % &modulo) + &modulo) % &modulo;
        let constant = MachineIntegerConstant::from_integer(self.modulus.format(), &residue)?;
        Some(Residue(KernelTerm::machine_word(
            self.modulus,
            constant.bits(),
        )))
    }

    fn word(&mut self, term: &SharedIntegerTerm) -> Option<Residue> {
        crate::instrumentation::record_deterministic_work(1);
        self.nodes += 1;
        if self.nodes > 64 {
            return None;
        }
        let modulus = self.modulus;
        Some(match term.node() {
            IntegerNode::Machine(machine)
                if machine.ty().format().bits() == modulus.format().bits() =>
            {
                self.observed = true;
                let root = machine.producer_root();
                if self.preserve_observation {
                    Residue(root.checking_machine_cast_preserving_sign_pairs(machine.ty(), modulus))
                } else {
                    Residue(root.with_machine_observation_type(modulus))
                }
            }
            IntegerNode::Constant(constant) => self.constant(constant)?,
            IntegerNode::Negate(inner) => {
                let inner = self.word(&inner)?;
                Residue::operation(
                    modulus,
                    Operation::Subtract,
                    self.constant(&BigInt::from(0))?,
                    inner,
                    self.preserve_observation,
                )?
            }
            _ => {
                let (operation, left, right) = Operation::of_shared(term)?;
                let left = self.word(&left)?;
                let right = self.word(&right)?;
                Residue::operation(modulus, operation, left, right, self.preserve_observation)?
            }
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
            IntegerNode::Machine(machine) if machine.ty().format().bits() == 32 => observed = true,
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
                    (
                        IntegerTerm::constant_i64(-3),
                        literal(ty.format().mask() - 2),
                    ),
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
                                let bits = literal(if n < 0 { ty.format().mask() } else { 1 });
                                let (left, right, roots) = if reversed {
                                    (other, expression.clone(), [&bits, &result])
                                } else {
                                    (expression.clone(), other, [&result, &bits])
                                };
                                let refused = cancels
                                    || (ty.format().is_signed() && (negative_constant || n < 0));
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
