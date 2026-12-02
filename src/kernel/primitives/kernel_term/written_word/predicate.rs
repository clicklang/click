//! Borrow the written identity of a predicate operand without exporting it.
use super::*;
use crate::kernel::execution_value::storage_keys::ScalarAtom;
use std::borrow::Cow;
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};

#[derive(Clone, Copy)]
pub(in crate::kernel) enum PredicateWord<'a> {
    Native(&'a OldMachineTerm),
    Arithmetic(&'a WrittenCompound),
    Root(&'a KernelTerm),
}

impl<'a> PredicateWord<'a> {
    pub(in crate::kernel) fn from_view(view: MachineOperandView<'a>) -> Option<Self> {
        let MachineOperandView::Shared(root) = view else {
            return None;
        };
        Self::from_slot(root.node().written_word_slot()?)
    }

    pub(in crate::kernel) fn from_slot(slot: &'a WrittenWordSlot) -> Option<Self> {
        let WrittenWordSlot::Compound(compound) = slot else {
            return None;
        };
        compound
            .is_leaf_arithmetic()
            .then_some(Self::Arithmetic(compound))
    }

    fn tokens(self) -> WordTokens<'a> {
        match self {
            Self::Arithmetic(compound) => WordTokens::Retained(compound.parts().iter()),
            Self::Native(word) => WordTokens::Native(vec![word]),
            Self::Root(_) => unreachable!("project the written root before token comparison"),
        }
    }
}

enum WordTokens<'a> {
    Retained(std::slice::Iter<'a, WrittenCompoundPart>),
    Native(Vec<&'a OldMachineTerm>),
}

enum WordToken<'a> {
    Binary(MachineBinaryOp, MachineIntegerType),
    Unary(&'a StoredMachineUnary),
    Leaf(Cow<'a, OldMachineTerm>),
}

impl<'a> Iterator for WordTokens<'a> {
    type Item = WordToken<'a>;

    fn next(&mut self) -> Option<Self::Item> {
        use WrittenCompoundPart as Part;
        Some(match self {
            Self::Retained(parts) => match parts.next()? {
                Part::Binary(operator, format) => WordToken::Binary(*operator, *format),
                Part::Unary(unary) => WordToken::Unary(unary),
                Part::Atom(leaf) => WordToken::Leaf(Cow::Owned(leaf.word())),
                _ => unreachable!("leaf arithmetic token"),
            },
            Self::Native(pending) => match pending.pop()? {
                OldMachineTerm::Binary {
                    op,
                    format,
                    left,
                    right,
                } => {
                    pending.extend([right.as_ref(), left.as_ref()]);
                    WordToken::Binary(*op, *format)
                }
                OldMachineTerm::RetainedUnary(unary) => WordToken::Unary(unary),
                leaf => WordToken::Leaf(Cow::Borrowed(leaf)),
            },
        })
    }
}

impl WordToken<'_> {
    fn cmp(&self, other: &Self) -> Ordering {
        use WordToken::*;
        match (self, other) {
            (Binary(op_a, fmt_a), Binary(op_b, fmt_b)) => (op_a, fmt_a).cmp(&(op_b, fmt_b)),
            (Unary(a), Unary(b)) => a.cmp(b),
            (Leaf(a), Leaf(b)) => a.cmp(b),
            _ => self.rank().cmp(&other.rank()),
        }
    }

    // The non-arithmetic variants lie on either side of Binary and Unary in
    // the written word order. Their relative order comes from the leaf cmp.
    fn rank(&self) -> u8 {
        match self {
            Self::Leaf(word)
                if matches!(
                    word.as_ref(),
                    OldMachineTerm::RetainedLiteral(_) | OldMachineTerm::RetainedVariable(_)
                ) =>
            {
                0
            }
            Self::Binary(..) => 1,
            Self::Unary(..) => 2,
            Self::Leaf(_) => 3,
        }
    }
}

impl Ord for PredicateWord<'_> {
    fn cmp(&self, other: &Self) -> Ordering {
        match (*self, *other) {
            (Self::Native(a), Self::Native(b)) => a.cmp(b),
            (Self::Arithmetic(a), Self::Arithmetic(b)) if std::ptr::eq(a, b) => Ordering::Equal,
            (Self::Root(left), Self::Root(right)) if left == right => Ordering::Equal,
            (Self::Root(root), right) => {
                let left = MachineOperandView::Shared(root).written_predicate_operand();
                PredicateWord::Native(&left).cmp(&right)
            }
            (left, Self::Root(root)) => {
                let right = MachineOperandView::Shared(root).written_predicate_operand();
                left.cmp(&PredicateWord::Native(&right))
            }
            (a, b) => {
                for (left, right) in a.tokens().zip(b.tokens()) {
                    let order = left.cmp(&right);
                    if !order.is_eq() {
                        return order;
                    }
                }
                Ordering::Equal
            }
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
        match self {
            Self::Native(word) => return word.hash(state),
            Self::Root(root) => {
                let operand = MachineOperandView::Shared(root);
                if let Some(leaf) = operand.written_leaf() {
                    ScalarAtom::written(leaf).hash(state);
                } else if !root.hash_leaf_binary_as_word(state) {
                    operand.written_predicate_operand().hash(state);
                }
                return;
            }
            Self::Arithmetic(_) => {}
        }
        for token in self.tokens() {
            match token {
                WordToken::Binary(operator, format) => {
                    2isize.hash(state);
                    operator.hash(state);
                    format.hash(state);
                }
                WordToken::Unary(unary) => {
                    3isize.hash(state);
                    unary.hash(state);
                }
                WordToken::Leaf(word) => word.hash(state),
            }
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

        let binary = |op, format, left, right| Word::Binary {
            op,
            format,
            left: Box::new(left),
            right: Box::new(right),
        };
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
            assert!(!compound.has_native_output());
        }
    }
}
