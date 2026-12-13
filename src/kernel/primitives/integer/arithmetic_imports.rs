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

impl<'a> Probe<'a> {
    pub(super) fn new(word: &'a OldMachineTerm) -> Option<Self> {
        if !matches!(
            word,
            OldMachineTerm::RetainedBinary { .. }
                | OldMachineTerm::RetainedUnary(_)
                | OldMachineTerm::Cast { .. }
        ) {
            return None;
        }
        arithmetic_depth(MachineOperandView::Old(word), true)?;
        let mut hash = crate::id_hash::FingerprintHasher::default();
        word.hash(&mut hash);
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
    if let (
        OldMachineTerm::RetainedBinary {
            format,
            op,
            left,
            right,
        },
        KernelTermNode::MachineBinary {
            format: ty,
            operator,
            arguments: [a, b],
        },
    ) = (word, root.node())
        && root.plain_word_depth().is_some()
        && (format, op, left.root(), right.root()) == (ty, operator, a, b)
    {
        return true;
    }
    arithmetic_depth(MachineOperandView::Old(word), true).is_some()
        && arithmetic_depth(MachineOperandView::Shared(root), true).is_some()
        && crate::kernel::ScalarStorageKey::written_arithmetic_child(root).matches_native(word)
}

pub(super) fn read_free_depth(word: &OldMachineTerm) -> Option<usize> {
    if !matches!(
        word,
        OldMachineTerm::RetainedBinary { .. } | OldMachineTerm::RetainedUnary(_)
    ) {
        return None;
    }
    arithmetic_depth(MachineOperandView::Old(word), false)
}

pub(super) fn read_free_root_depth(root: &KernelTerm) -> Option<usize> {
    if !matches!(
        root.node(),
        KernelTermNode::MachineBinary { .. } | KernelTermNode::MachineUnary { .. }
    ) {
        return None;
    }
    arithmetic_depth(MachineOperandView::Shared(root), false)
}

/// Count the longest written path. A shared prefix contributes its height at
/// every incoming edge, while its leaves are inspected only once in this query.
fn arithmetic_depth(root: MachineOperandView<'_>, allow_casts: bool) -> Option<usize> {
    enum Task<'a> {
        Visit(MachineOperandView<'a>),
        Finish(Option<u64>, usize),
    }
    let mut known = HashMap::new();
    let mut heights = Vec::new();
    let mut pending = vec![Task::Visit(root)];
    while let Some(task) = pending.pop() {
        match task {
            Task::Visit(view) => {
                let id = match view {
                    MachineOperandView::Shared(node) => {
                        if let Some(height) = node.plain_word_depth() {
                            heights.push(height);
                            continue;
                        }
                        Some(node.id())
                    }
                    MachineOperandView::Old(_) => None,
                };
                if let Some(height) = id.and_then(|key| known.get(&key)) {
                    heights.push(*height);
                    continue;
                }
                if let Some((_, _, [left, right])) = view.binary() {
                    pending.extend([Task::Finish(id, 2), Task::Visit(right), Task::Visit(left)]);
                } else if let Some((_, _, child)) = view.unary() {
                    pending.extend([Task::Finish(id, 1), Task::Visit(child)]);
                } else if allow_casts && let Some((_, _, _, child)) = view.cast() {
                    pending.extend([Task::Finish(id, 1), Task::Visit(child)]);
                } else {
                    if let WrittenMachineLeaf::Variable(name) = view.written_leaf()?
                        && (crate::kernel::registered_load_kind_for_variable(&name).is_some()
                            || (!allow_casts && crate::kernel::is_load_variable(&name)))
                    {
                        return None;
                    }
                    heights.push(1);
                    if let Some(key) = id {
                        known.insert(key, 1);
                    }
                }
            }
            Task::Finish(id, arity) => {
                let children = heights.len() - arity;
                let height = 1 + heights.drain(children..).max()?;
                if let Some(key) = id {
                    known.insert(key, height);
                }
                heights.push(height);
            }
        }
    }
    heights.pop()
}
