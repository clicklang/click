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
                | OldMachineTerm::RetainedUnary(_)
                | OldMachineTerm::Cast { .. }
        ) {
            return None;
        }
        let mut hash = crate::id_hash::FingerprintHasher::default();
        for (token, _) in tokens(MachineOperandView::Old(word)) {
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
        matches_native_root(self.word, root)
    }
}

pub(super) fn matches_native_root(word: &OldMachineTerm, root: &KernelTerm) -> bool {
    let mut retained = tokens(MachineOperandView::Shared(root));
    for (token, _) in tokens(MachineOperandView::Old(word)) {
        let Some(token) = token else {
            return false;
        };
        if retained.next().map(|(token, _)| token) != Some(Some(token)) {
            return false;
        }
    }
    retained.next().is_none()
}

pub(super) fn read_free_depth(word: &OldMachineTerm) -> Option<usize> {
    if !matches!(
        word,
        OldMachineTerm::Binary { .. } | OldMachineTerm::RetainedUnary(_)
    ) {
        return None;
    }
    let mut depth = 0;
    for (token, level) in tokens(MachineOperandView::Old(word)) {
        match token? {
            Token::Cast(..) => return None,
            Token::Leaf(WrittenMachineLeaf::Variable(variable))
                if crate::kernel::is_load_variable(&variable) =>
            {
                return None;
            }
            _ => {}
        }
        depth = depth.max(level);
    }
    Some(depth)
}

fn tokens(root: MachineOperandView<'_>) -> impl Iterator<Item = (Option<Token>, usize)> + '_ {
    let mut pending = vec![(root, 1)];
    std::iter::from_fn(move || {
        let (node, depth) = pending.pop()?;
        let token = if let Some((format, operation, [left, right])) = node.binary() {
            pending.extend([(right, depth + 1), (left, depth + 1)]);
            Some(Token::Binary(operation, format))
        } else if let Some((format, operation, operand)) = node.unary() {
            pending.push((operand, depth + 1));
            Some(Token::Unary(operation, format))
        } else if let Some((spelling, from, to, operand)) = node.cast() {
            pending.push((operand, depth + 1));
            Some(Token::Cast(spelling, from, to))
        } else {
            node.written_leaf()
                .filter(|leaf| {
                    !matches!(leaf, WrittenMachineLeaf::Variable(variable)
                        if crate::kernel::registered_load_kind_for_variable(variable).is_some())
                })
                .map(Token::Leaf)
        };
        Some((token, depth))
    })
}
