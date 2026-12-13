//! A match whose scrutinee's class holds a constructor equals its taken arm.
//!
//! Lowering keeps a written `match` as written, even on a known constructor
//! (`docs/internals/raise-lower-principle.md`), so checking selects the arm.
//! Each interned match is filed under its scrutinee's class. When that class
//! holds a constructor witness, at registration or when a union first brings
//! one, the match's node joins the node of its taken arm with the
//! constructor's fields substituted. Only the matches filed under the class
//! that learned the constructor are revisited, and each match fires once.
//! Nothing is scanned: a union folds the smaller waiting set into the larger.
use super::TermClasses;
use crate::kernel::equality_graph::AlgebraicOperand;
use crate::kernel::{
    AlgebraicTerm, AlgebraicTermNode, CarrierWidth as W, KernelTerm, KernelTermExport,
    KernelTermImport, KernelTermNode, StoredAlgebraicTerm,
};
use crate::persistent::{PersistentMap, PersistentSet};
use std::sync::Arc;

/// The carrier a match's node was interned at, where its arm is interned too.
#[derive(Clone, Copy, Debug)]
pub(super) enum MatchCarrier {
    Machine(W),
    Integer,
    Algebraic,
}

#[derive(Clone, Default)]
pub(super) struct ConstructorMatches {
    /// A waiting match by its node: its retained form and carrier.
    matches: PersistentMap<u64, (KernelTerm, MatchCarrier)>,
    /// The matches waiting on each scrutinee class.
    waiting: PersistentMap<u64, PersistentSet<u64>>,
    /// Matches interned but not yet filed under their scrutinee's class.
    registrations: Vec<(u64, KernelTerm, MatchCarrier)>,
    /// Matches whose scrutinee's class holds this constructor.
    firings: Vec<(u64, Arc<StoredAlgebraicTerm>)>,
    firing: bool,
}

impl TermClasses {
    /// File the match `term`, interned as `node` at `carrier`, once the
    /// current interning ends.
    pub(super) fn queue_constructor_match(
        &mut self,
        node: u64,
        term: KernelTerm,
        carrier: MatchCarrier,
    ) {
        if self.constructor_matches.matches.contains_key(&node) {
            return;
        }
        self.constructor_matches
            .registrations
            .push((node, term, carrier));
    }

    /// File one queued match under its scrutinee's class. Returns false when
    /// none is queued.
    pub(super) fn register_queued_constructor_match(&mut self) -> bool {
        let Some((node, term, carrier)) = self.constructor_matches.registrations.pop() else {
            return false;
        };
        crate::instrumentation::record_deterministic_work(1);
        let KernelTermNode::Match(matched) = term.node() else {
            return true;
        };
        let Ok(scrutinee) = KernelTermExport::default().algebraic(&matched.arguments[0]) else {
            return true;
        };
        let scrutinee_node = self.intern_algebraic(&scrutinee);
        if matches!(scrutinee.node, AlgebraicTermNode::Constructor { .. }) {
            self.retain_algebraic_constructor(scrutinee_node, scrutinee.into());
        }
        let class = self.root(scrutinee_node);
        self.constructor_matches
            .matches
            .insert(node, (term.clone(), carrier));
        let waiting = self
            .constructor_matches
            .waiting
            .get(&class)
            .cloned()
            .unwrap_or_default();
        self.constructor_matches
            .waiting
            .insert(class, waiting.with_value(node));
        if let Some(witness) = self.algebraic_constructors.get(&class).cloned() {
            self.constructor_matches.firings.push((node, witness));
        }
        true
    }

    /// Record `witness`, a constructor, as the witness of `node`'s class when
    /// it has none, and queue the matches waiting on that class. A root
    /// witness keeps its root; its written form is built only if a caller
    /// asks for it.
    pub(super) fn retain_algebraic_constructor(&mut self, node: u64, witness: StoredAlgebraicTerm) {
        let class = self.root(node);
        if self.algebraic_constructors.contains_key(&class) {
            return;
        }
        let witness = Arc::new(witness);
        self.algebraic_constructors.insert(class, witness.clone());
        self.queue_waiting_matches(class, &witness);
    }

    fn queue_waiting_matches(&mut self, class: u64, witness: &Arc<StoredAlgebraicTerm>) {
        let Some(waiting) = self.constructor_matches.waiting.get(&class).cloned() else {
            return;
        };
        for node in waiting.iter() {
            crate::instrumentation::record_deterministic_work(1);
            if self.constructor_matches.matches.contains_key(node) {
                self.constructor_matches
                    .firings
                    .push((*node, witness.clone()));
            }
        }
    }

    /// Before `moved` joins `kept`: when exactly one side holds a constructor
    /// witness, the other side's waiting matches now see it. Fold the
    /// smaller waiting set into the larger.
    pub(super) fn merge_constructor_matches(&mut self, moved: u64, kept: u64) {
        let kept_witness = self.algebraic_constructors.get(&kept).cloned();
        let moved_witness = self.algebraic_constructors.get(&moved).cloned();
        match (kept_witness, moved_witness) {
            (None, Some(witness)) => self.queue_waiting_matches(kept, &witness),
            (Some(witness), None) => self.queue_waiting_matches(moved, &witness),
            _ => {}
        }
        let Some(moved_waiting) = self.constructor_matches.waiting.get(&moved).cloned() else {
            return;
        };
        self.constructor_matches.waiting.remove(&moved);
        let kept_waiting = self
            .constructor_matches
            .waiting
            .get(&kept)
            .cloned()
            .unwrap_or_default();
        let (mut merged, smaller) = if kept_waiting.len() < moved_waiting.len() {
            (moved_waiting, kept_waiting)
        } else {
            (kept_waiting, moved_waiting)
        };
        for node in smaller.iter() {
            crate::instrumentation::record_deterministic_work(1);
            merged = merged.with_value(*node);
        }
        self.constructor_matches.waiting.insert(kept, merged);
    }

    /// Join each queued match with its taken arm. Runs outside a union.
    pub(super) fn fire_queued_constructor_matches(&mut self) {
        if self.closing || self.constructor_matches.firing {
            return;
        }
        self.constructor_matches.firing = true;
        while let Some((node, witness)) = self.constructor_matches.firings.pop() {
            crate::instrumentation::record_deterministic_work(1);
            let Some((term, carrier)) = self.constructor_matches.matches.get(&node).cloned() else {
                continue;
            };
            self.constructor_matches.matches.remove(&node);
            let Some(arm) = taken_arm(&term, &witness) else {
                continue;
            };
            let arm_node = match carrier {
                MatchCarrier::Machine(width) => Some(self.intern_shared_machine(&arm, width)),
                MatchCarrier::Integer => KernelTermExport::default()
                    .integer(&arm)
                    .ok()
                    .map(|value| self.intern_shared_integer(&value)),
                MatchCarrier::Algebraic => {
                    Some(self.intern_algebraic_operand(AlgebraicOperand::Root(&arm)))
                }
            };
            let Some(arm_node) = arm_node else {
                continue;
            };
            self.register_pending_loads();
            self.close(vec![(node, arm_node)]);
        }
        self.constructor_matches.firing = false;
    }
}

/// The arm of the match `term` that the constructor `witness` selects, with
/// the constructor's fields substituted for the arm's bindings.
fn taken_arm(term: &KernelTerm, witness: &StoredAlgebraicTerm) -> Option<KernelTerm> {
    let KernelTermNode::Match(matched) = term.node() else {
        return None;
    };
    let mut matched = matched.clone();
    matched.arguments[0] = match witness.root() {
        Some(root) => root.clone(),
        None => KernelTermImport::default().algebraic(witness.old_form()),
    };
    crate::kernel::proof::term_rewrite::TermRewrite::reduce_constructor_match(&matched)
}
