//! The exact written guard and arms of an admitted UInt64 conditional.
use super::*;
use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::sync::Arc;

#[derive(Clone)]
pub(in crate::kernel::primitives) struct RetainedConditionalWord {
    guard: StoredConditionTerm,
    arms: [WideWordProducer; 2],
}

impl RetainedConditionalWord {
    pub(in crate::kernel::primitives) const RANK: isize = 4;

    fn key<const SIGNED: bool>(
        root: KernelTerm,
        guard: StoredConditionTerm,
        arms: [RetainedWord64<SIGNED>; 2],
    ) -> RetainedWord64<SIGNED> {
        RetainedWord64(WideWordProducer::Atom(
            root,
            ExactWrittenKey::Conditional(Arc::new(Self {
                guard,
                arms: arms.map(|arm| arm.0),
            })),
        ))
    }

    fn of(word: &WideWordProducer) -> Option<&Arc<Self>> {
        match word {
            WideWordProducer::Atom(_, ExactWrittenKey::Conditional(key)) => Some(key),
            _ => None,
        }
    }

    #[cfg(test)]
    pub(super) fn from_written<const SIGNED: bool>(
        word: OldMachineTerm,
    ) -> Option<RetainedWord64<SIGNED>> {
        enum Task {
            Word(OldMachineTerm),
            Finish(StoredConditionTerm),
        }
        let mut pending = vec![Task::Word(word)];
        let mut values = Vec::new();
        while let Some(task) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            match task {
                Task::Word(OldMachineTerm::If {
                    condition,
                    then_term,
                    else_term,
                }) => {
                    if !RetainedWord64::<SIGNED>::accepts_boolean_guard(&condition.kernel_operand())
                    {
                        return None;
                    }
                    pending.extend([
                        Task::Finish(condition),
                        Task::Word(*else_term),
                        Task::Word(*then_term),
                    ]);
                }
                Task::Word(word) => values.push(RetainedWord64::<SIGNED>::from_exact_word(word)?),
                Task::Finish(guard) => {
                    let no: RetainedWord64<SIGNED> = values.pop()?;
                    let yes: RetainedWord64<SIGNED> = values.pop()?;
                    let root = KernelTerm::machine_if_shared(
                        RetainedWord64::<SIGNED>::FORMAT,
                        [
                            guard.kernel_operand(),
                            yes.operand_root().clone(),
                            no.operand_root().clone(),
                        ],
                    );
                    values.push(Self::key(root, guard, [yes, no]));
                }
            }
        }
        values.pop()
    }

    pub(super) fn from_root<const SIGNED: bool>(
        root: &KernelTerm,
    ) -> Option<RetainedWord64<SIGNED>> {
        let mut pending = vec![(root, false)];
        let mut admitted = HashMap::new();
        while let Some((term, ready)) = pending.pop() {
            if admitted.contains_key(&term.id()) {
                continue;
            }
            crate::instrumentation::record_deterministic_work(1);
            let KernelTermNode::If {
                arguments: [condition, yes, no],
            } = term.node()
            else {
                admitted.insert(term.id(), RetainedWord64::<SIGNED>::from_exact_root(term)?);
                continue;
            };
            if !ready {
                if !RetainedWord64::<SIGNED>::accepts_boolean_guard(condition) {
                    return None;
                }
                pending.extend([(term, true), (no, false), (yes, false)]);
                continue;
            }
            let guard = StoredConditionTerm::from_root(condition.clone())?;
            let arms = [
                admitted.get(&yes.id())?.clone(),
                admitted.get(&no.id())?.clone(),
            ];
            admitted.insert(term.id(), Self::key(term.clone(), guard, arms));
        }
        admitted.remove(&root.id())
    }
}

impl std::fmt::Debug for RetainedConditionalWord {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("RetainedConditionalWord")
            .field(
                "arms",
                &self.arms.each_ref().map(|arm| arm.operand_root().id()),
            )
            .finish()
    }
}

impl Ord for RetainedConditionalWord {
    fn cmp(&self, other: &Self) -> Ordering {
        let order = self.guard.cmp(&other.guard);
        if !order.is_eq() {
            return order;
        }
        let mut pending = vec![
            (&self.arms[1], &other.arms[1]),
            (&self.arms[0], &other.arms[0]),
        ];
        let mut compared = HashSet::new();
        while let Some((left, right)) = pending.pop() {
            let order = match (Self::of(left), Self::of(right)) {
                (Some(a), Some(b))
                    if Arc::ptr_eq(a, b) || !compared.insert((Arc::as_ptr(a), Arc::as_ptr(b))) =>
                {
                    continue;
                }
                (Some(a), Some(b)) => {
                    pending.extend([(&a.arms[1], &b.arms[1]), (&a.arms[0], &b.arms[0])]);
                    a.guard.cmp(&b.guard)
                }
                _ => left.cmp(right),
            };
            if !order.is_eq() {
                return order;
            }
        }
        Ordering::Equal
    }
}

impl PartialOrd for RetainedConditionalWord {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for RetainedConditionalWord {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Eq for RetainedConditionalWord {}

impl Hash for RetainedConditionalWord {
    fn hash<H: Hasher>(&self, state: &mut H) {
        // Match the legacy prefix stream, with each written arm in order.
        Self::RANK.hash(state);
        self.guard.hash(state);
        let mut pending = vec![&self.arms[1], &self.arms[0]];
        while let Some(arm) = pending.pop() {
            if let Some(key) = Self::of(arm) {
                Self::RANK.hash(state);
                key.guard.hash(state);
                pending.extend([&key.arms[1], &key.arms[0]]);
            } else {
                arm.hash(state);
            }
        }
    }
}
