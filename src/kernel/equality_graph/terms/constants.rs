//! Literal values and selected conditional witnesses on shared term roots.
use super::{MachineAtom, PendingUnions, TermClasses};
use crate::kernel::MachineCastSpelling;
use crate::kernel::assumptions::SignedConstantResolution;
use crate::kernel::prelude::*;

#[derive(Clone, Default)]
pub(super) struct ScalarWitnesses {
    variables: crate::persistent::PersistentMap<u64, Variable>,
    conditionals:
        crate::persistent::PersistentMap<u64, crate::persistent::PersistentSet<MachineAtom>>,
    inverse_bytes: crate::persistent::PersistentMap<u64, crate::persistent::PersistentSet<u64>>,
}

pub(in crate::kernel::equality_graph) enum ScalarLeaf {
    Constant(u32),
    Variable(Variable),
}

impl TermClasses {
    pub(super) fn register_scalar_variable(&mut self, id: u64, variable: Variable) {
        self.scalar_witnesses.variables.insert(id, variable);
    }

    pub(in crate::kernel::equality_graph) fn scalar_leaf_of_class(
        &self,
        id: u64,
    ) -> Option<ScalarLeaf> {
        match self.scalar_constant_of_class(id) {
            SignedConstantResolution::Known(value) => Some(ScalarLeaf::Constant(value as u32)),
            SignedConstantResolution::Ambiguous => None,
            SignedConstantResolution::Unknown => self
                .scalar_witnesses
                .variables
                .get(&self.root(id))
                .copied()
                .map(ScalarLeaf::Variable),
        }
    }

    pub(super) fn register_scalar_witness(&mut self, term: &OldMachineTerm, node: u64) {
        self.register_scalar_witness_view(crate::kernel::MachineOperandView::Old(term), node);
    }

    pub(super) fn register_scalar_witness_view(
        &mut self,
        term: crate::kernel::MachineOperandView<'_>,
        node: u64,
    ) {
        let root = self.root(node);
        let key = MachineAtom::from_operand(MachineIntegerType::Int32, term);
        if term.conditional_view().is_some() {
            let terms = self
                .scalar_witnesses
                .conditionals
                .get(&root)
                .cloned()
                .unwrap_or_default();
            if !terms.contains(&key) {
                self.class_links.set_weight(root, self.weight(root) + 1);
                self.scalar_witnesses
                    .conditionals
                    .insert(root, terms.with_value(key.clone()));
            }
        }
    }

    pub(super) fn register_byte_inverse(&mut self, result: u64, byte: u64) {
        let root = self.root(result);
        let bytes = self
            .scalar_witnesses
            .inverse_bytes
            .get(&root)
            .cloned()
            .unwrap_or_default();
        if !bytes.contains(&byte) {
            self.class_links.set_weight(root, self.weight(root) + 1);
            self.scalar_witnesses
                .inverse_bytes
                .insert(root, bytes.with_value(byte));
        }
        let mut pending = PendingUnions::default();
        self.inverse_byte_values(
            root,
            Some(&crate::persistent::PersistentSet::default().with_value(byte)),
            &mut pending,
        );
        self.close_pending(pending);
    }

    /// The constant of the byte `u` given the constant of `int8(u)`. A known
    /// signed value `k` in `-128..=127` is the conversion of exactly one byte,
    /// `k mod 256`. A value outside that range is the conversion of no byte: the
    /// context is contradictory, and the byte is left as it was rather than given
    /// a value it cannot have. `Unknown` and `Ambiguous` add nothing.
    fn inverse_byte_values(
        &mut self,
        root: u64,
        selected: Option<&crate::persistent::PersistentSet<u64>>,
        pending: &mut PendingUnions,
    ) {
        let Some(value @ -128..=127) = self.int32_constants.get(&root).copied() else {
            return;
        };
        let bytes = selected.cloned().unwrap_or_else(|| {
            self.scalar_witnesses
                .inverse_bytes
                .get(&root)
                .cloned()
                .unwrap_or_default()
        });
        if bytes.is_empty() {
            return;
        }
        let value = self.intern_node(super::Node::Int32(MachineAtom::literal(
            MachineIntegerType::Int32,
            u128::from(value as i8 as u8),
        )));
        for byte in bytes.iter() {
            pending.push((*byte, value));
        }
    }

    pub(super) fn merge_scalar_witnesses(
        &mut self,
        moved: u64,
        kept: u64,
        kept_was_settled: bool,
        pending: &mut PendingUnions,
    ) {
        if let Some(variable) = self.scalar_witnesses.variables.get(&moved).copied() {
            self.scalar_witnesses.variables.remove(&moved);
            let variable = self
                .scalar_witnesses
                .variables
                .get(&kept)
                .copied()
                .map_or(variable, |prior| prior.min(variable));
            self.scalar_witnesses.variables.insert(kept, variable);
        }
        if self.scalar_conflicts.contains(&moved) {
            self.scalar_conflicts = self.scalar_conflicts.without_value(&moved);
            self.mark_scalar_conflict(kept);
            let uses = self.constant_uses.get(&moved).cloned().unwrap_or_default();
            for id in uses.iter() {
                self.mark_scalar_conflict(*id);
            }
        }
        let moved_members = self.scalar_witnesses.conditionals.get(&moved).cloned();
        self.scalar_witnesses.conditionals.remove(&moved);
        if let Some(moved_members) = moved_members {
            let mut members = self
                .scalar_witnesses
                .conditionals
                .get(&kept)
                .cloned()
                .unwrap_or_default();
            for member in moved_members.iter() {
                members = members.with_value(member.clone());
            }
            self.scalar_witnesses.conditionals.insert(kept, members);
        }
        let new_inverse_bytes = self.scalar_witnesses.inverse_bytes.get(&moved).cloned();
        self.scalar_witnesses.inverse_bytes.remove(&moved);
        if let Some(moved_bytes) = &new_inverse_bytes {
            let mut bytes = self
                .scalar_witnesses
                .inverse_bytes
                .get(&kept)
                .cloned()
                .unwrap_or_default();
            for byte in moved_bytes.iter() {
                bytes = bytes.with_value(*byte);
            }
            self.scalar_witnesses.inverse_bytes.insert(kept, bytes);
        }
        if self.int32_constants.contains_key(&kept) {
            if !kept_was_settled {
                self.inverse_byte_values(kept, None, pending);
            } else if let Some(bytes) = new_inverse_bytes.as_ref() {
                self.inverse_byte_values(kept, Some(bytes), pending);
            }
        }
    }

    pub(in crate::kernel::equality_graph) fn scalar_constant_of_class(
        &self,
        id: u64,
    ) -> SignedConstantResolution {
        let root = self.root(id);
        if self.scalar_conflicts.contains(&root) {
            return SignedConstantResolution::Ambiguous;
        }
        self.int32_constants
            .get(&root)
            .map_or(SignedConstantResolution::Unknown, |value| {
                SignedConstantResolution::Known(i64::from(*value))
            })
    }
    pub(in crate::kernel::equality_graph) fn scalar_conditional_members(
        &self,
        id: u64,
    ) -> Vec<MachineAtom> {
        self.scalar_witnesses
            .conditionals
            .get(&self.root(id))
            .into_iter()
            .flat_map(|members| members.iter())
            .cloned()
            .collect()
    }
}

/// The operand of an integer conversion between types that fit a 32-bit
/// word, such as a signed byte read or a C narrowing conversion, with its
/// source and destination. Its constant is a function of the operand's.
pub(super) fn word_cast_operand(
    term: &OldMachineTerm,
) -> Option<(
    &OldMachineTerm,
    crate::kernel::MachineIntegerType,
    crate::kernel::MachineIntegerType,
)> {
    match term {
        OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            value,
            from: source,
            to: destination,
        } if source.format().bits() <= 32 && destination.format().bits() <= 32 => {
            Some((value, *source, *destination))
        }
        _ => None,
    }
}

/// The byte load a signed byte read converts, when its operand is one.
///
/// Inverting `int8(u) == k` needs `u` in `0..=255`, the domain on which the
/// conversion is injective. A `UInt8` memory load (or the registered
/// variable naming one) holds exactly one byte, zero-extended, whatever
/// produced the term, so its range is structural rather than a fact. Other
/// operands are folded forward but never inverted.
pub(super) fn signed_byte_load_operand(term: &OldMachineTerm) -> Option<&OldMachineTerm> {
    let operand = term.signed_byte_operand()?;
    let read = crate::kernel::eval::viewed_as_written_read(operand)?;
    (read.borrowed_identity().1 == crate::kernel::LoadKind::UInt8).then_some(operand)
}

/// Folds an arithmetic term from its operands' resolutions: `Ambiguous` if
/// any operand is, the evaluated constant if every operand is known, and
/// `Unknown` otherwise (including a term that is not arithmetic).
pub(in crate::kernel) fn fold_arithmetic(
    term: &OldMachineTerm,
    mut operand: impl FnMut(&OldMachineTerm) -> SignedConstantResolution,
) -> SignedConstantResolution {
    // TODO(M5-delete): W2/X: written-word arithmetic folding; deleted with
    // `MachineOperandView::Old`, not ported.
    // Literal operands need no contextual class query or recursion guard.
    let mut operand = |term: &OldMachineTerm| {
        signed_bitvector_constant(term)
            .map(SignedConstantResolution::Known)
            .unwrap_or_else(|| operand(term))
    };
    if let Some((operator, left, right)) = term.as_binary()
        && operator.is_bitvector32()
    {
        return match (operand(left), operand(right)) {
            (SignedConstantResolution::Ambiguous, _) | (_, SignedConstantResolution::Ambiguous) => {
                SignedConstantResolution::Ambiguous
            }
            (SignedConstantResolution::Known(left), SignedConstantResolution::Known(right)) => {
                SignedConstantResolution::from_term(operator.build(
                    OldMachineTerm::constant(left as i32 as u32),
                    OldMachineTerm::constant(right as i32 as u32),
                ))
            }
            _ => SignedConstantResolution::Unknown,
        };
    }
    match term {
        crate::kernel::OldMachineTerm::RetainedUnary(unary)
            if unary.parts().0.format().bits() == 32 =>
        {
            let value = unary.written_child();
            operand(value).map(|value| {
                OldMachineTerm::bitwise_not(OldMachineTerm::constant(value as i32 as u32))
            })
        }
        // The conversion's own constant fold: a byte constant `c` in
        // `0..=255` converts to its two's-complement value, and a constant
        // outside the byte range stays unfolded (`Unknown`).
        term => match word_cast_operand(term) {
            Some((value, source, destination)) => operand(value).map(|value| {
                OldMachineTerm::machine_integer_cast(
                    source,
                    destination,
                    OldMachineTerm::constant(value as i32 as u32),
                )
            }),
            None => SignedConstantResolution::Unknown,
        },
    }
}

impl TermClasses {
    pub(super) fn mark_scalar_conflict(&mut self, id: u64) {
        let mut pending = vec![id];
        while let Some(id) = pending.pop() {
            let root = self.root(id);
            if self.scalar_conflicts.contains(&root) {
                continue;
            }
            self.scalar_conflicts = self.scalar_conflicts.with_value(root);
            if let Some(uses) = self.constant_uses.get(&root) {
                pending.extend(uses.iter().copied());
            }
        }
    }
}
