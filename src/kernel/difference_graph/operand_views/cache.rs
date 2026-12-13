//! Shared range queries retain only the inputs they actually read. Graph
//! updates invalidate those queries and their parents; unrelated facts keep
//! the cached prefix. Persistent maps isolate cloned proof branches.
use super::*;
use crate::persistent::PersistentSet;
use std::sync::{Arc, Mutex};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(in crate::kernel::difference_graph) enum Kind {
    Resolve,
    ModularResolve,
    Interval,
}
pub(in crate::kernel::difference_graph) type QueryKey = (Kind, Domain, u64);

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(in crate::kernel::difference_graph) enum Read {
    Operand(Domain, Key),
    Node(NodeId),
    Truncation,
    Query(QueryKey),
}
#[derive(Clone, Copy)]
pub(super) enum Answer {
    Resolve(Option<Affine>),
    Interval((i128, i128)),
}
#[derive(Clone)]
struct Entry {
    _root: crate::kernel::KernelTerm,
    answer: Answer,
    reads: Arc<[Read]>,
}
#[derive(Clone, Default)]
pub(super) struct Cache {
    entries: PersistentMap<QueryKey, Entry>,
    readers: PersistentMap<Read, PersistentSet<QueryKey>>,
}
#[derive(Default)]
pub(in crate::kernel::difference_graph) struct SharedQueryCache(Mutex<Cache>);
impl Clone for SharedQueryCache {
    fn clone(&self) -> Self {
        Self(Mutex::new(self.0.lock().expect("range cache").clone()))
    }
}
impl SharedQueryCache {
    pub(super) fn lock(&self) -> std::sync::MutexGuard<'_, Cache> {
        self.0.lock().expect("range cache")
    }
    pub(in crate::kernel::difference_graph) fn invalidate(&self, input: Read) {
        let mut cache = self.lock();
        if !cache.readers.contains_key(&input) {
            return;
        }
        let mut pending = vec![input];
        while let Some(input) = pending.pop() {
            charge();
            let users = cache.readers.get(&input).cloned().unwrap_or_default();
            cache.readers.remove(&input);
            for user in users.iter() {
                charge();
                if let Some(entry) = cache.entries.get(user).cloned() {
                    cache.entries.remove(user);
                    for read in entry.reads.iter() {
                        let users = cache
                            .readers
                            .get(read)
                            .cloned()
                            .unwrap_or_default()
                            .without_value(user);
                        if users.is_empty() {
                            cache.readers.remove(read);
                        } else {
                            cache.readers.insert(read.clone(), users);
                        }
                    }
                    pending.push(Read::Query(*user));
                }
            }
        }
    }
}
impl Cache {
    pub(super) fn get(&self, key: &QueryKey) -> Option<Answer> {
        charge();
        self.entries.get(key).map(|entry| entry.answer)
    }
    pub(super) fn insert(
        &mut self,
        key: QueryKey,
        root: &crate::kernel::KernelTerm,
        answer: Answer,
        mut reads: Vec<Read>,
    ) {
        reads.sort();
        reads.dedup();
        for read in &reads {
            charge();
            let users = self
                .readers
                .get(read)
                .cloned()
                .unwrap_or_default()
                .with_value(key);
            self.readers.insert(read.clone(), users);
        }
        self.entries.insert(
            key,
            Entry {
                _root: root.clone(),
                answer,
                reads: reads.into(),
            },
        );
    }
}

#[cfg(test)]
mod tests {
    use super::super::*;
    use crate::kernel::{CompareRelation, KernelTerm, StoredConditionTerm, VerificationSession};

    fn variable(n: u64) -> KernelTerm {
        KernelTerm::variable(
            crate::kernel::KernelType::Program(crate::kernel::ProgramType::Int32),
            crate::kernel::Variable(998100 + n),
        )
    }
    fn literal(n: u32) -> KernelTerm {
        KernelTerm::int32_literal(n)
    }
    fn binary(op: MachineBinaryOp, a: &KernelTerm, b: &KernelTerm) -> KernelTerm {
        KernelTerm::machine_binary_folded(
            MachineIntegerType::Int32,
            op,
            [V::Shared(a), V::Shared(b)],
        )
    }
    fn compare(relation: CompareRelation, a: &KernelTerm, b: &KernelTerm) -> StoredConditionTerm {
        StoredConditionTerm::word32_compare_views(
            MachineIntegerType::Int32,
            relation,
            [V::Shared(a), V::Shared(b)],
        )
    }
    fn range(graph: &mut DifferenceGraph, value: &KernelTerm, lo: u32, hi: u32) {
        graph.assume_stored_condition(
            &compare(CompareRelation::LessEqual, &literal(lo), value),
            true,
        );
        graph.assume_stored_condition(
            &compare(CompareRelation::LessEqual, value, &literal(hi)),
            true,
        );
    }
    fn interval(graph: &DifferenceGraph, term: &KernelTerm) -> (i128, i128) {
        Query::new(graph).interval(Domain::Int32, V::Shared(term))
    }
    #[test]
    fn cached_missing_nodes_and_tightened_bounds_follow_only_the_changed_branch() {
        let _session = VerificationSession::enter();
        let x = variable(0);
        let sum = binary(MachineBinaryOp::Add, &x, &literal(1));
        let empty = DifferenceGraph::new();
        assert_eq!(interval(&empty, &sum), Domain::Int32.range());
        let mut parent = empty.clone();
        range(&mut parent, &x, 0, 10);
        assert_eq!(interval(&parent, &sum), (1, 11));
        assert_eq!(interval(&empty, &sum), Domain::Int32.range());
        let mut child = parent.clone();
        range(&mut child, &x, 0, 4);
        assert_eq!(interval(&child, &sum), (1, 5));
        assert_eq!(interval(&parent, &sum), (1, 11));
        child.assume_stored_condition(&compare(CompareRelation::Equal, &x, &literal(2)), true);
        assert_eq!(interval(&child, &sum), (3, 3));
    }
    #[test]
    fn cached_subtraction_tracks_new_and_tightened_edges() {
        let _session = VerificationSession::enter();
        let (x, y) = (variable(1), variable(2));
        let difference = binary(MachineBinaryOp::Subtract, &x, &y);
        let mut parent = DifferenceGraph::new();
        range(&mut parent, &x, 0, 100);
        range(&mut parent, &y, 0, 100);
        assert_eq!(interval(&parent, &difference), (-100, 100));
        let mut child = parent.clone();
        child.assume_stored_condition(&compare(CompareRelation::LessEqual, &x, &y), true);
        assert_eq!(interval(&child, &difference), (-100, 0));
        child.assume_stored_condition(&compare(CompareRelation::LessThan, &x, &y), true);
        assert_eq!(interval(&child, &difference), (-100, -1));
        assert_eq!(interval(&parent, &difference), (-100, 100));
    }
    #[test]
    fn cached_structural_range_notices_an_explicit_compound_node() {
        let _session = VerificationSession::enter();
        let (x, y) = (variable(3), variable(4));
        let product = binary(MachineBinaryOp::Multiply, &x, &y);
        let mut graph = DifferenceGraph::new();
        range(&mut graph, &x, 0, 10);
        range(&mut graph, &y, 0, 10);
        assert_eq!(interval(&graph, &product), (0, 100));
        graph.assume_stored_condition(
            &compare(CompareRelation::LessEqual, &product, &literal(7)),
            true,
        );
        assert_eq!(interval(&graph, &product), (0, 7));
    }
    #[test]
    fn cached_ranges_follow_truncated_neighbor_updates() {
        let _session = VerificationSession::enter();
        let source = variable(10);
        let leaves: Vec<_> = (0..EDGE_LIMIT + 4)
            .map(|i| variable(20 + i as u64))
            .collect();
        let mut parent = DifferenceGraph::new();
        range(&mut parent, &source, 0, 100);
        for leaf in &leaves {
            range(&mut parent, leaf, 0, 100);
            parent
                .assume_stored_condition(&compare(CompareRelation::LessEqual, leaf, &source), true);
        }
        let term = binary(MachineBinaryOp::Add, leaves.last().unwrap(), &literal(1));
        assert_eq!(interval(&parent, &term), (1, 101));
        let mut child = parent.clone();
        range(&mut child, &source, 0, 3);
        assert!(!child.truncated.is_empty());
        assert_eq!(interval(&child, &term), (1, 4));
        range(&mut child, &source, 0, 1);
        assert_eq!(interval(&child, &term), (1, 2));
        assert_eq!(interval(&parent, &term), (1, 101));
    }
    #[test]
    fn cached_wide_word_ranges_follow_the_other_signedness() {
        let _session = VerificationSession::enter();
        let int64 = MachineIntegerType::Int64;
        let x = KernelTerm::variable(
            crate::kernel::KernelType::Program(crate::kernel::ProgramType::Int64),
            crate::kernel::Variable(998160),
        );
        let unsigned = x.with_machine_observation_type(MachineIntegerType::UInt64);
        let read = |graph: &DifferenceGraph| {
            Query::new(graph).interval(Domain::UInt64, V::Shared(&unsigned))
        };
        let at_most = |a: &KernelTerm, b: &KernelTerm| {
            StoredConditionTerm::signed_word64_order_views(
                CompareRelation::LessEqual,
                V::Shared(a),
                V::Shared(b),
            )
        };
        let word = |n: u64| KernelTerm::machine_word(int64, u128::from(n));
        let mut parent = DifferenceGraph::new();
        assert_eq!(read(&parent), Domain::UInt64.range());
        parent.assume_stored_condition(&at_most(&word(0), &x), true);
        parent.assume_stored_condition(&at_most(&x, &word(10)), true);
        assert_eq!(read(&parent), (0, 10));
        let mut child = parent.clone();
        child.assume_stored_condition(&at_most(&x, &word(4)), true);
        assert_eq!(read(&child), (0, 4));
        assert_eq!(read(&parent), (0, 10));
    }
}
