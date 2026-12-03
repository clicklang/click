//! Borrow the structural identity of a written predicate operand.
use super::*;
use crate::kernel::execution_value::storage_keys::{ScalarAtom, ScalarStorageKey};
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};

#[derive(Clone, Copy)]
pub(in crate::kernel) enum PredicateWord<'a> {
    Native(&'a OldMachineTerm),
    Arithmetic(&'a KernelTerm),
    Match(&'a KernelTerm),
    Root(&'a KernelTerm),
}

impl<'a> PredicateWord<'a> {
    pub(in crate::kernel) fn from_view(view: MachineOperandView<'a>) -> Option<Self> {
        let MachineOperandView::Shared(root) = view else {
            return None;
        };
        (matches!(
            root.node(),
            KernelTermNode::MachineBinary { .. } | KernelTermNode::MachineUnary { .. }
        ) && root.0.key.0.written_arithmetic
            == super::super::written_unary::WrittenArithmetic::Leaves)
            .then_some(Self::Arithmetic(root))
    }

    pub(in crate::kernel) fn from_predicate_view(view: MachineOperandView<'a>) -> Option<Self> {
        if let MachineOperandView::Shared(root) = view
            && matches!(root.node(), KernelTermNode::Match(_))
        {
            return Some(Self::Match(root));
        }
        Self::from_view(view)
    }

    pub(in crate::kernel) fn from_slot(slot: &'a WrittenWordSlot) -> Option<Self> {
        let WrittenWordSlot::Produced(producer) = slot else {
            return None;
        };
        Self::from_view(MachineOperandView::Shared(producer.root()?))
    }

    fn compare_native(root: &KernelTerm, other: &OldMachineTerm) -> Ordering {
        match other {
            OldMachineTerm::RetainedLiteral(_) | OldMachineTerm::RetainedVariable(_) => {
                Ordering::Greater
            }
            OldMachineTerm::RetainedBinary {
                op,
                format,
                left,
                right,
            } => {
                let KernelTermNode::MachineBinary {
                    operator,
                    format: ty,
                    arguments: [a, b],
                } = root.node()
                else {
                    return Ordering::Greater;
                };
                (operator, ty)
                    .cmp(&(op, format))
                    .then_with(|| StoredBinaryOperand::compare_roots(a, left.root()))
                    .then_with(|| StoredBinaryOperand::compare_roots(b, right.root()))
            }
            OldMachineTerm::RetainedUnary(unary) => {
                root.scalar_storage_key().cmp(unary.storage_key())
            }
            _ => Ordering::Less,
        }
    }

    fn compare_match_native(root: &KernelTerm, other: &OldMachineTerm) -> Ordering {
        match other {
            OldMachineTerm::AlgebraicMatch { .. } => root
                .scalar_storage_key()
                .cmp(&ScalarStorageKey::native(other)),
            OldMachineTerm::RetainedLiteral(_)
            | OldMachineTerm::RetainedVariable(_)
            | OldMachineTerm::RetainedBinary { .. }
            | OldMachineTerm::RetainedUnary(_)
            | OldMachineTerm::If { .. }
            | OldMachineTerm::RangeFold { .. }
            | OldMachineTerm::PureFunctionApplication { .. }
            | OldMachineTerm::ClickFunctionApplication { .. } => Ordering::Greater,
            _ => Ordering::Less,
        }
    }
}

impl Ord for PredicateWord<'_> {
    fn cmp(&self, other: &Self) -> Ordering {
        match (*self, *other) {
            (Self::Native(a), Self::Native(b)) => a.cmp(b),
            (Self::Root(left), Self::Root(right)) if left == right => Ordering::Equal,
            (Self::Root(root), right) => {
                let word = MachineOperandView::Shared(root).written_predicate_operand();
                PredicateWord::Native(&word).cmp(&right)
            }
            (left, Self::Root(root)) => {
                let word = MachineOperandView::Shared(root).written_predicate_operand();
                left.cmp(&PredicateWord::Native(&word))
            }
            (Self::Match(a), Self::Match(b)) if a == b => Ordering::Equal,
            (Self::Match(a), Self::Match(b)) => a.scalar_storage_key().cmp(&b.scalar_storage_key()),
            (Self::Match(a), Self::Native(b)) => Self::compare_match_native(a, b),
            (Self::Native(a), Self::Match(b)) => Self::compare_match_native(b, a).reverse(),
            (Self::Match(_), Self::Arithmetic(_)) => Ordering::Greater,
            (Self::Arithmetic(_), Self::Match(_)) => Ordering::Less,
            (Self::Arithmetic(a), Self::Arithmetic(b)) if a == b => Ordering::Equal,
            (Self::Arithmetic(a), Self::Arithmetic(b)) => {
                a.scalar_storage_key().cmp(&b.scalar_storage_key())
            }
            (Self::Arithmetic(a), Self::Native(b)) => Self::compare_native(a, b),
            (Self::Native(a), Self::Arithmetic(b)) => Self::compare_native(b, a).reverse(),
        }
    }
}
impl PartialOrd for PredicateWord<'_> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Eq for PredicateWord<'_> {}
impl PartialEq for PredicateWord<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Hash for PredicateWord<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match *self {
            Self::Match(root) => {
                8isize.hash(state);
                root.scalar_storage_key().hash(state);
            }
            Self::Native(word @ OldMachineTerm::AlgebraicMatch { .. }) => {
                8isize.hash(state);
                ScalarStorageKey::native(word).hash(state);
            }
            Self::Native(word) => word.hash(state),
            Self::Root(root) => {
                let operand = MachineOperandView::Shared(root);
                if let Some(leaf) = operand.written_leaf() {
                    ScalarAtom::written(leaf).hash(state);
                } else if !root.hash_leaf_binary_as_word(state) {
                    let written = operand.written_predicate_operand();
                    PredicateWord::Native(&written).hash(state);
                }
            }

            Self::Arithmetic(root) => match root.node() {
                KernelTermNode::MachineBinary {
                    format,
                    operator,
                    arguments,
                } => {
                    2isize.hash(state);
                    operator.hash(state);
                    format.hash(state);
                    for child in arguments {
                        if let Some(leaf) = MachineOperandView::Shared(child).written_leaf() {
                            ScalarAtom::written(leaf).hash(state);
                        } else {
                            ScalarStorageKey::written_arithmetic_child(child)
                                .hash_word_operand(state);
                        }
                    }
                }
                KernelTermNode::MachineUnary { .. } => {
                    3isize.hash(state);
                    root.scalar_storage_key().hash(state);
                }
                _ => unreachable!("written arithmetic"),
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retained_predicate_arithmetic_matches_written_order_and_hash() {
        use MachineBinaryOp::{Add, Multiply, Subtract};
        use MachineIntegerType::{Int32, UInt32};
        use OldMachineTerm as Word;
        use std::hash::DefaultHasher;

        let binary = |op, format, left, right| Word::written_binary(format, op, left, right);
        let nested = || {
            binary(
                Multiply,
                Int32,
                Word::var(Variable(99171)),
                Word::constant(3),
            )
        };
        let samples = [
            binary(Add, Int32, nested(), Word::constant(1)),
            binary(Add, UInt32, nested(), Word::constant(1)),
            binary(Add, Int32, nested(), Word::constant(2)),
            binary(Subtract, Int32, nested(), Word::constant(1)),
            binary(
                Add,
                Int32,
                Word::written_unary(Int32, MachineUnaryOp::BitwiseNot, nested()),
                Word::constant(1),
            ),
        ];
        let roots = samples
            .each_ref()
            .map(|word| KernelTerm::written_machine_operand(Int32, word));
        let hash = |operand: PredicateWord<'_>| {
            let mut state = DefaultHasher::new();
            operand.hash(&mut state);
            state.finish()
        };
        for (i, sample) in samples.iter().enumerate() {
            let retained = PredicateWord::from_view(MachineOperandView::Shared(&roots[i]))
                .expect("retained arithmetic");
            assert_eq!(hash(retained), hash(PredicateWord::Native(sample)));
            for other in &samples {
                assert_eq!(
                    retained.cmp(&PredicateWord::Native(other)),
                    sample.cmp(other)
                );
            }
            let PredicateWord::Arithmetic(compound) = retained else {
                unreachable!()
            };
            assert!(!compound.has_cached_native_argument());
        }
    }
}
