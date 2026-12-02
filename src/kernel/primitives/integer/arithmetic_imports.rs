//! Read-free native arithmetic can borrow its retained import as the key's
//! collision witness. A cold lookup does not build a second tree or token array.
use super::*;
use std::cell::RefCell;

thread_local! {
    static IMPORTS: RefCell<HashMap<(MachineIntegerType, u64), Vec<SharedMachineIntegerTerm>>> =
        Default::default();
}

pub(super) fn clear() {
    IMPORTS.with(|imports| imports.borrow_mut().clear());
}

pub(super) struct Probe<'a> {
    word: &'a OldMachineTerm,
    fingerprint: u64,
}

#[derive(Eq, PartialEq, Hash)]
enum Token {
    Binary(MachineBinaryOp, MachineIntegerType),
    Unary(MachineUnaryOp, MachineIntegerType),
    Cast(MachineCastSpelling, MachineIntegerType, MachineIntegerType),
    Leaf(WrittenMachineLeaf),
}

impl<'a> Probe<'a> {
    pub(super) fn new(word: &'a OldMachineTerm) -> Option<Self> {
        if !matches!(
            word,
            OldMachineTerm::Binary { .. }
                | OldMachineTerm::Unary { .. }
                | OldMachineTerm::Cast { .. }
        ) {
            return None;
        }
        let mut hash = crate::id_hash::FingerprintHasher::default();
        for token in tokens(MachineOperandView::Old(word)) {
            token?.hash(&mut hash);
        }
        Some(Self {
            word,
            fingerprint: hash.finish(),
        })
    }

    pub(super) fn get(&self, ty: MachineIntegerType) -> Option<SharedMachineIntegerTerm> {
        IMPORTS.with(|imports| {
            imports
                .borrow()
                .get(&(ty, self.fingerprint))?
                .iter()
                .find(|stored| self.matches(stored))
                .cloned()
        })
    }

    pub(super) fn remember(&self, value: &SharedMachineIntegerTerm) -> bool {
        // The ordinary importer can change a registered variable into a
        // load, or normalize a cast's written source. Such a root is not a
        // collision witness for this input.
        if !self.matches(value) {
            return false;
        }
        IMPORTS.with(|imports| {
            let mut imports = imports.borrow_mut();
            let entries = imports.entry((value.ty(), self.fingerprint)).or_default();
            if !entries.iter().any(|stored| stored == value) {
                entries.push(value.clone());
            }
        });
        true
    }

    fn matches(&self, stored: &SharedMachineIntegerTerm) -> bool {
        let Some(root) = stored.shared_operand() else {
            return false;
        };
        tokens(MachineOperandView::Old(self.word)).eq(tokens(MachineOperandView::Shared(root)))
    }
}

fn tokens(root: MachineOperandView<'_>) -> impl Iterator<Item = Option<Token>> + '_ {
    let mut pending = vec![root];
    std::iter::from_fn(move || {
        let node = pending.pop()?;
        Some(
            if let Some((format, operation, [left, right])) = node.binary() {
                pending.extend([right, left]);
                Some(Token::Binary(operation, format))
            } else if let Some((format, operation, operand)) = node.unary() {
                pending.push(operand);
                Some(Token::Unary(operation, format))
            } else if let Some((spelling, from, to, operand)) = node.cast() {
                pending.push(operand);
                Some(Token::Cast(spelling, from, to))
            } else {
                node.written_leaf()
                    .filter(|leaf| {
                        !matches!(leaf, WrittenMachineLeaf::Variable(variable)
                        if crate::kernel::registered_load_kind_for_variable(variable).is_some())
                    })
                    .map(Token::Leaf)
            },
        )
    })
}
