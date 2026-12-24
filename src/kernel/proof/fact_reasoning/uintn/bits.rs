//! Check a law at an arbitrary bit position. At most six independent
//! input bits fit in one truth table. Treat opaque words (including a
//! nonzero literal) as independent inputs unless they have the same root.
//! This proves a statement for every bit at once, with no choice of width.
use super::{Comparison, KernelTerm, Op, Relation, application, literal, word_at};

struct Position<'a> {
    parameter: &'a str,
    remaining: usize,
    inputs: Vec<u64>,
    // Assignments still possible under the selected word equalities.
    possible: u64,
}

impl Position<'_> {
    fn read(&mut self, word: &KernelTerm) -> Option<u64> {
        self.remaining = self.remaining.checked_sub(1)?;
        crate::instrumentation::record_deterministic_work(1);
        if !word_at(word, self.parameter) {
            return None;
        }
        if let Some((op, name, args)) = application(word) {
            if name != self.parameter {
                return None;
            }
            match (op, args) {
                (Op::Literal, [_]) if literal(word, name, 0) => return Some(0),
                (Op::Complement, [a]) => return Some(!self.read(a)?),
                (Op::And, [a, b]) => return Some(self.read(a)? & self.read(b)?),
                (Op::Or, [a, b]) => return Some(self.read(a)? | self.read(b)?),
                (Op::Xor, [a, b]) => return Some(self.read(a)? ^ self.read(b)?),
                (Op::Add, [a, b]) => {
                    let (a, b) = (self.read(a)?, self.read(b)?);
                    // If no bit can have two ones, the low bit generates
                    // no carry and induction gives no carry at any bit.
                    if a & b & self.possible == 0 {
                        return Some(a | b);
                    }
                }
                _ => {}
            }
        }
        // Bit i of a column gives the input bit in assignment i.
        const COLUMNS: [u64; 6] = [
            0xaaaa_aaaa_aaaa_aaaa,
            0xcccc_cccc_cccc_cccc,
            0xf0f0_f0f0_f0f0_f0f0,
            0xff00_ff00_ff00_ff00,
            0xffff_0000_ffff_0000,
            0xffff_ffff_0000_0000,
        ];
        if let Some(i) = self.inputs.iter().position(|&id| word.id() == id) {
            return Some(COLUMNS[i]);
        }
        let column = *COLUMNS.get(self.inputs.len())?;
        self.inputs.push(word.id());
        Some(column)
    }
}

pub(super) fn equal_at_every_position(
    left: &KernelTerm,
    right: &KernelTerm,
    premises: &[Comparison],
    parameter: &str,
) -> Option<bool> {
    let mut bit = Position {
        parameter,
        remaining: 64,
        inputs: Vec::new(),
        possible: u64::MAX,
    };
    for premise in premises {
        // Word disequality says that *some* bit differs. It says
        // nothing about the bit under consideration.
        if premise.op != Relation::Equal || !premise.truth {
            return None;
        }
        let disagreement = bit.read(&premise.left)? ^ bit.read(&premise.right)?;
        bit.possible &= !disagreement;
    }
    let disagreement = bit.read(left)? ^ bit.read(right)?;
    Some(disagreement & bit.possible == 0)
}
