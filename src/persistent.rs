use std::borrow::Borrow;
use std::cmp::Ordering;
use std::collections::HashMap;
use std::fmt;
use std::sync::{Arc, Weak};

/// Persistent union by size. A fork shares the maps, and a root lookup
/// follows at most a logarithmic number of parent links.
#[derive(Clone, Debug)]
pub(crate) struct PersistentComponents<K: Ord> {
    parents: PersistentMap<K, K>,
    sizes: PersistentMap<K, usize>,
}

impl<K: Ord> Default for PersistentComponents<K> {
    fn default() -> Self {
        Self {
            parents: PersistentMap::default(),
            sizes: PersistentMap::default(),
        }
    }
}

impl<K: Ord + Clone> PersistentComponents<K> {
    pub(crate) fn root<'a>(&'a self, mut key: &'a K) -> &'a K {
        while let Some(parent) = self.parents.get(key) {
            crate::instrumentation::record_deterministic_work(1);
            key = parent;
        }
        key
    }

    pub(crate) fn parent(&self, key: &K) -> Option<&K> {
        self.parents.get(key)
    }

    /// The changed links between two snapshots of the union forest.
    pub(crate) fn parent_changes<'a>(
        &'a self,
        newer: &'a Self,
    ) -> impl Iterator<Item = (&'a K, Option<&'a K>, Option<&'a K>)> + 'a
    where
        K: PartialEq,
    {
        self.parents.diff(&newer.parents)
    }

    /// Return the surviving root and the absorbed root when two classes join.
    pub(crate) fn join(&mut self, left: &K, right: &K) -> Option<(K, K)> {
        let mut left = self.root(left);
        let mut right = self.root(right);
        if left == right {
            return None;
        }
        let mut a = self.sizes.get(left).copied().unwrap_or(1);
        let mut b = self.sizes.get(right).copied().unwrap_or(1);
        if a < b {
            std::mem::swap(&mut left, &mut right);
            std::mem::swap(&mut a, &mut b);
        }
        let (left, right) = (left.clone(), right.clone());
        self.parents.insert(right.clone(), left.clone());
        self.sizes.remove(&right);
        self.sizes.insert(left.clone(), a + b);
        Some((left, right))
    }
}

#[cfg(any(test, feature = "test-support"))]
thread_local! {
    static NODE_ALLOCATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static PERSISTENT_WORK: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(any(test, feature = "test-support"))]
pub(crate) fn record_persistent_work(units: usize) {
    PERSISTENT_WORK.with(|work| work.set(work.get().saturating_add(units)));
}

#[cfg(not(any(test, feature = "test-support")))]
pub(crate) fn record_persistent_work(_units: usize) {}

/// A persistent AVL map. Clones share the complete root. Mutable updates
/// reuse exclusive nodes and copy only the search path and rotation nodes
/// where sharing requires it.
#[derive(Clone)]
pub struct PersistentMap<K, V> {
    root: Option<Arc<Node<K, V>>>,
    len: usize,
}

struct Node<K, V> {
    key: Arc<K>,
    value: Arc<V>,
    left: Option<Arc<Node<K, V>>>,
    right: Option<Arc<Node<K, V>>>,
    height: u16,
    #[cfg(any(test, feature = "test-support"))]
    subtree_len: usize,
}

/// A lazy maximum over a persistent map. Its owner chooses the value summary
/// and the cache lifetime. Sharing either a subtree or its value shares the
/// corresponding computation, without adding metadata to general map writes.
pub(crate) struct PersistentMapMaxMemo<K, V, T> {
    nodes: HashMap<usize, (Weak<Node<K, V>>, Option<T>)>,
    values: HashMap<usize, (Weak<V>, Option<T>)>,
    value_max: fn(&V) -> Option<T>,
    next_sweep: usize,
}

impl<K, V, T: Copy + Ord> PersistentMapMaxMemo<K, V, T> {
    pub(crate) fn new(value_max: fn(&V) -> Option<T>) -> Self {
        Self {
            nodes: HashMap::new(),
            values: HashMap::new(),
            value_max,
            next_sweep: 1024,
        }
    }

    pub(crate) fn clear(&mut self) {
        *self = Self::new(self.value_max);
    }

    pub(crate) fn maximum(&mut self, map: &PersistentMap<K, V>) -> Option<T> {
        let maximum = map.root.as_ref().and_then(|node| self.subtree(node));
        if self.nodes.len() >= self.next_sweep {
            self.nodes.retain(|_, (node, _)| node.strong_count() != 0);
            self.values
                .retain(|_, (value, _)| value.strong_count() != 0);
            self.next_sweep = self.nodes.len().saturating_mul(2).max(1024);
        }
        maximum
    }

    fn subtree(&mut self, node: &Arc<Node<K, V>>) -> Option<T> {
        // The weak handle keeps the address from being reused while it is a key.
        let key = Arc::as_ptr(node) as usize;
        if let Some((_, maximum)) = self.nodes.get(&key) {
            return *maximum;
        }
        // Tree maintenance is indexed work. Charge the deterministic
        // collection counter when a binding's payload is actually read.
        record_persistent_work(1);
        let value_key = Arc::as_ptr(&node.value) as usize;
        let (_, value) = self.values.entry(value_key).or_insert_with(|| {
            crate::instrumentation::record_deterministic_work(1);
            let maximum = (self.value_max)(&node.value);
            (Arc::downgrade(&node.value), maximum)
        });
        let maximum = (*value)
            .max(node.left.as_ref().and_then(|child| self.subtree(child)))
            .max(node.right.as_ref().and_then(|child| self.subtree(child)));
        self.nodes.insert(key, (Arc::downgrade(node), maximum));
        maximum
    }
}

impl<K, V> Default for PersistentMap<K, V> {
    fn default() -> Self {
        Self { root: None, len: 0 }
    }
}

impl<K: Ord, V> PersistentMap<K, V> {
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn get<Q: Ord + ?Sized>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
    {
        self.get_by(|stored| key.cmp(stored.borrow()))
    }

    /// The comparator orders the query relative to a stored key, using K's ordering.
    pub(crate) fn get_by(&self, compare: impl FnMut(&K) -> Ordering) -> Option<&V> {
        self.get_key_value_by(compare).map(|(_, value)| value)
    }

    pub fn get_key_value<Q: Ord + ?Sized>(&self, key: &Q) -> Option<(&K, &V)>
    where
        K: Borrow<Q>,
    {
        self.get_key_value_by(|stored| key.cmp(stored.borrow()))
    }

    pub(crate) fn get_key_value_by(
        &self,
        mut compare: impl FnMut(&K) -> Ordering,
    ) -> Option<(&K, &V)> {
        // The visited nodes are counted here and recorded once: the counter is
        // a thread-local the test build cannot inline, and a lookup is the
        // most frequent operation.
        let mut visited = 0;
        let mut node = self.root.as_ref();
        let found = loop {
            let Some(current) = node else {
                break None;
            };
            visited += 1;
            match compare(current.key.as_ref()) {
                Ordering::Less => node = current.left.as_ref(),
                Ordering::Equal => break Some((current.key.as_ref(), current.value.as_ref())),
                Ordering::Greater => node = current.right.as_ref(),
            }
        };
        record_persistent_work(visited);
        found
    }

    pub fn contains_key<Q: Ord + ?Sized>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
    {
        self.get(key).is_some()
    }

    #[cfg(any(test, feature = "test-support"))]
    /// Select by ordinal without enumerating the prefix.
    pub(crate) fn get_index(&self, mut index: usize) -> Option<(&K, &V)> {
        let mut node = self.root.as_deref();
        while let Some(current) = node {
            record_persistent_work(1);
            let left = current.left.as_ref().map_or(0, |node| node.subtree_len);
            match index.cmp(&left) {
                Ordering::Less => node = current.left.as_deref(),
                Ordering::Equal => return Some((current.key.as_ref(), current.value.as_ref())),
                Ordering::Greater => {
                    index -= left + 1;
                    node = current.right.as_deref();
                }
            }
        }
        None
    }

    /// Greatest entry, found by the tree's right spine.
    pub fn last(&self) -> Option<(&K, &V)> {
        let mut node = self.root.as_deref()?;
        loop {
            record_persistent_work(1);
            match node.right.as_deref() {
                Some(right) => node = right,
                None => return Some((node.key.as_ref(), node.value.as_ref())),
            }
        }
    }

    /// Returns the greatest entry whose key is strictly less than `key`.
    pub(crate) fn get_less_than(&self, key: &K) -> Option<(&K, &V)> {
        let mut node = self.root.as_deref();
        let mut candidate = None;
        while let Some(current) = node {
            record_persistent_work(1);
            match key.cmp(current.key.as_ref()) {
                Ordering::Less | Ordering::Equal => node = current.left.as_deref(),
                Ordering::Greater => {
                    candidate = Some((current.key.as_ref(), current.value.as_ref()));
                    node = current.right.as_deref();
                }
            }
        }
        candidate
    }

    /// Returns the least entry whose key is strictly greater than `key`.
    pub fn get_greater_than(&self, key: &K) -> Option<(&K, &V)> {
        let mut node = self.root.as_deref();
        let mut candidate = None;
        while let Some(current) = node {
            record_persistent_work(1);
            match key.cmp(current.key.as_ref()) {
                Ordering::Less => {
                    candidate = Some((current.key.as_ref(), current.value.as_ref()));
                    node = current.left.as_deref();
                }
                Ordering::Equal | Ordering::Greater => node = current.right.as_deref(),
            }
        }
        candidate
    }

    pub fn with_inserted(&self, key: K, value: V) -> Self {
        let (root, inserted) = insert_node(self.root.as_ref(), Arc::new(key), Arc::new(value));
        Self {
            root: Some(root),
            len: self.len + usize::from(inserted),
        }
    }

    /// Update one binding while retaining structural sharing with cloned maps.
    pub fn insert(&mut self, key: K, value: V) {
        self.len += usize::from(Node::insert_mut(
            &mut self.root,
            Arc::new(key),
            Arc::new(value),
        ));
    }

    pub fn remove(&mut self, key: &K) {
        self.len -= usize::from(Node::remove_mut(&mut self.root, key));
    }

    pub(crate) fn without_key(&self, key: &K) -> Self {
        let (root, removed) = remove_node(self.root.as_ref(), key);
        Self {
            root,
            len: self.len - usize::from(removed),
        }
    }

    pub fn iter(&self) -> PersistentMapIter<'_, K, V> {
        PersistentMapIter::new(self.root.as_deref(), self.len)
    }

    pub fn values(&self) -> impl DoubleEndedIterator<Item = &V> + ExactSizeIterator {
        self.iter().map(|(_, value)| value)
    }

    pub(crate) fn keys(&self) -> impl DoubleEndedIterator<Item = &K> + ExactSizeIterator {
        self.iter().map(|(key, _)| key)
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn lookup_comparisons(&self, key: &K) -> usize {
        let mut comparisons = 0;
        let mut node = self.root.as_ref();
        while let Some(current) = node {
            comparisons += 1;
            match key.cmp(current.key.as_ref()) {
                Ordering::Less => node = current.left.as_ref(),
                Ordering::Equal => return comparisons,
                Ordering::Greater => node = current.right.as_ref(),
            }
        }
        comparisons
    }

    pub fn shares_root_with(&self, other: &Self) -> bool {
        match (&self.root, &other.root) {
            (Some(left), Some(right)) => Arc::ptr_eq(left, right),
            (None, None) => true,
            _ => false,
        }
    }

    /// The entries on which `self` and `other` differ, in ascending key
    /// order: a key with its value on each side, `None` where that side
    /// lacks it.
    ///
    /// Subtrees and values the two maps share are skipped by identity, so
    /// for maps derived from one another, or from one base, by `k` updates
    /// the walk is proportional to the `k` changed paths, not to the maps.
    pub fn diff<'a>(
        &'a self,
        other: &'a Self,
    ) -> impl Iterator<Item = (&'a K, Option<&'a V>, Option<&'a V>)> + 'a
    where
        V: PartialEq,
    {
        self.changed_entries(other)
            .filter(|(_, left, right)| left != right)
    }

    /// Entries inserted, removed, or supplied a different value allocation.
    /// Callers can compare producer identity even when logical values coincide.
    pub(crate) fn changed_entries<'a>(&'a self, other: &'a Self) -> PersistentMapDiff<'a, K, V> {
        PersistentMapDiff {
            left: self.root.iter().map(DiffItem::Tree).collect(),
            right: other.root.iter().map(DiffItem::Tree).collect(),
        }
    }
}

/// One side of a [`PersistentMap::diff`] walk: a stack whose top is the
/// next unvisited part of the map in key order, either a whole subtree or
/// one entry.
enum DiffItem<'a, K, V> {
    Tree(&'a Arc<Node<K, V>>),
    Entry(&'a Node<K, V>),
}

pub(crate) struct PersistentMapDiff<'a, K, V> {
    left: Vec<DiffItem<'a, K, V>>,
    right: Vec<DiffItem<'a, K, V>>,
}

fn expand<K, V>(stack: &mut Vec<DiffItem<'_, K, V>>) {
    let Some(DiffItem::Tree(node)) = stack.pop() else {
        unreachable!("only a subtree expands")
    };
    record_persistent_work(1);
    if let Some(right) = &node.right {
        stack.push(DiffItem::Tree(right));
    }
    stack.push(DiffItem::Entry(node));
    if let Some(left) = &node.left {
        stack.push(DiffItem::Tree(left));
    }
}

impl<'a, K: Ord, V> Iterator for PersistentMapDiff<'a, K, V> {
    type Item = (&'a K, Option<&'a V>, Option<&'a V>);

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            match (self.left.last(), self.right.last()) {
                (None, None) => return None,
                // Both walks stand at one shared subtree: it holds the same
                // entries on both sides at the same position.
                (Some(DiffItem::Tree(left)), Some(DiffItem::Tree(right)))
                    if Arc::ptr_eq(left, right) =>
                {
                    self.left.pop();
                    self.right.pop();
                }
                // Open the taller subtree first, so a subtree the other side
                // shares comes to the top on both.
                (Some(DiffItem::Tree(left)), Some(DiffItem::Tree(right))) => {
                    let (left_height, right_height) = (left.height, right.height);
                    if left_height >= right_height {
                        expand(&mut self.left);
                    }
                    if right_height >= left_height {
                        expand(&mut self.right);
                    }
                }
                (Some(DiffItem::Tree(_)), _) => expand(&mut self.left),
                (_, Some(DiffItem::Tree(_))) => expand(&mut self.right),
                (Some(DiffItem::Entry(left)), Some(DiffItem::Entry(right))) => {
                    let (left, right) = (*left, *right);
                    match left.key.as_ref().cmp(right.key.as_ref()) {
                        Ordering::Less => {
                            self.left.pop();
                            return Some((left.key.as_ref(), Some(left.value.as_ref()), None));
                        }
                        Ordering::Greater => {
                            self.right.pop();
                            return Some((right.key.as_ref(), None, Some(right.value.as_ref())));
                        }
                        Ordering::Equal => {
                            self.left.pop();
                            self.right.pop();
                            if !Arc::ptr_eq(&left.value, &right.value) {
                                return Some((
                                    left.key.as_ref(),
                                    Some(left.value.as_ref()),
                                    Some(right.value.as_ref()),
                                ));
                            }
                        }
                    }
                }
                (Some(DiffItem::Entry(left)), None) => {
                    let left = *left;
                    self.left.pop();
                    return Some((left.key.as_ref(), Some(left.value.as_ref()), None));
                }
                (None, Some(DiffItem::Entry(right))) => {
                    let right = *right;
                    self.right.pop();
                    return Some((right.key.as_ref(), None, Some(right.value.as_ref())));
                }
            }
        }
    }
}

impl<K: Ord, V> FromIterator<(K, V)> for PersistentMap<K, V> {
    fn from_iter<T: IntoIterator<Item = (K, V)>>(iter: T) -> Self {
        let mut map = Self::default();
        map.extend(iter);
        map
    }
}

impl<K: Ord, V> Extend<(K, V)> for PersistentMap<K, V> {
    fn extend<T: IntoIterator<Item = (K, V)>>(&mut self, iter: T) {
        for (key, value) in iter {
            self.insert(key, value);
        }
    }
}

impl<'a, K: Ord, V> IntoIterator for &'a PersistentMap<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = PersistentMapIter<'a, K, V>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<K: Ord + PartialEq, V: PartialEq> PartialEq for PersistentMap<K, V> {
    /// O(1) for maps sharing a root (a clone, or a context compared with
    /// itself through a fact-context memo); otherwise proportional to the
    /// parts the two maps do not share (see [`PersistentMap::diff`]).
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && (self.shares_root_with(other) || self.diff(other).next().is_none())
    }
}

impl<K: Ord + Eq, V: Eq> Eq for PersistentMap<K, V> {}

impl<K: Ord, V: PartialOrd> PartialOrd for PersistentMap<K, V> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        if self.shares_root_with(other) {
            return Some(Ordering::Equal);
        }
        self.iter().partial_cmp(other.iter())
    }
}

/// In key order, as `BTreeMap`'s order: entries compared lexicographically.
impl<K: Ord, V: Ord> Ord for PersistentMap<K, V> {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.shares_root_with(other) {
            return Ordering::Equal;
        }
        self.iter().cmp(other.iter())
    }
}

/// As `BTreeMap` hashes: the length, then every entry in key order.
impl<K: Ord + std::hash::Hash, V: std::hash::Hash> std::hash::Hash for PersistentMap<K, V> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_usize(self.len);
        for (key, value) in self.iter() {
            key.hash(state);
            value.hash(state);
        }
    }
}

impl<K: Ord + fmt::Debug, V: fmt::Debug> fmt::Debug for PersistentMap<K, V> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.debug_map().entries(self.iter()).finish()
    }
}

pub struct PersistentMapIter<'a, K, V> {
    front: Vec<&'a Node<K, V>>,
    back: Vec<&'a Node<K, V>>,
    remaining: usize,
}

impl<'a, K, V> PersistentMapIter<'a, K, V> {
    fn new(root: Option<&'a Node<K, V>>, remaining: usize) -> Self {
        let mut iter = Self {
            front: Vec::new(),
            back: Vec::new(),
            remaining,
        };
        iter.push_front(root);
        iter.push_back(root);
        iter
    }

    fn push_front(&mut self, mut node: Option<&'a Node<K, V>>) {
        while let Some(current) = node {
            self.front.push(current);
            node = current.left.as_deref();
        }
    }

    fn push_back(&mut self, mut node: Option<&'a Node<K, V>>) {
        while let Some(current) = node {
            self.back.push(current);
            node = current.right.as_deref();
        }
    }
}

impl<'a, K, V> Iterator for PersistentMapIter<'a, K, V> {
    type Item = (&'a K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        self.remaining -= 1;
        let node = self.front.pop()?;
        self.push_front(node.right.as_deref());
        Some((node.key.as_ref(), node.value.as_ref()))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}

impl<'a, K, V> DoubleEndedIterator for PersistentMapIter<'a, K, V> {
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        self.remaining -= 1;
        let node = self.back.pop()?;
        self.push_back(node.left.as_deref());
        Some((node.key.as_ref(), node.value.as_ref()))
    }
}

impl<K, V> ExactSizeIterator for PersistentMapIter<'_, K, V> {}

#[derive(Clone)]
pub struct PersistentSet<T> {
    map: PersistentMap<T, ()>,
}

impl<T: Ord + PartialEq> PartialEq for PersistentSet<T> {
    fn eq(&self, other: &Self) -> bool {
        self.map == other.map
    }
}

impl<T: Ord + Eq> Eq for PersistentSet<T> {}

impl<T: Ord + fmt::Debug> fmt::Debug for PersistentSet<T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.map.fmt(formatter)
    }
}

impl<T> Default for PersistentSet<T> {
    fn default() -> Self {
        Self {
            map: PersistentMap::default(),
        }
    }
}

impl<T: Ord> PersistentSet<T> {
    pub fn with_value(&self, value: T) -> Self {
        Self {
            map: self.map.with_inserted(value, ()),
        }
    }

    pub(crate) fn get<Q: Ord + ?Sized>(&self, value: &Q) -> Option<&T>
    where
        T: Borrow<Q>,
    {
        self.map.get_key_value(value).map(|(key, ())| key)
    }

    pub fn contains<Q: Ord + ?Sized>(&self, value: &Q) -> bool
    where
        T: Borrow<Q>,
    {
        self.map.get(value).is_some()
    }

    pub fn last(&self) -> Option<&T> {
        self.map.last().map(|(key, ())| key)
    }

    /// Greatest member strictly below `value`, without enumerating the set.
    pub(crate) fn get_less_than(&self, value: &T) -> Option<&T> {
        self.map.get_less_than(value).map(|(key, ())| key)
    }

    /// Least member strictly above `value`, without enumerating the set.
    pub(crate) fn get_greater_than(&self, value: &T) -> Option<&T> {
        self.map.get_greater_than(value).map(|(key, ())| key)
    }

    pub fn without_value(&self, value: &T) -> Self {
        Self {
            map: self.map.without_key(value),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }

    pub(crate) fn len(&self) -> usize {
        self.map.len()
    }

    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &T> + ExactSizeIterator {
        self.map.keys()
    }

    /// Own the shared root; visiting the first value does not collect the set.
    pub(crate) fn owned_values(&self) -> OwnedSetValues<T> {
        OwnedSetValues {
            next: self.map.root.clone(),
            stack: Vec::new(),
        }
    }

    #[cfg(any(test, feature = "test-support"))]
    pub(crate) fn lookup_comparisons(&self, value: &T) -> usize {
        self.map.lookup_comparisons(value)
    }

    pub fn shares_root_with(&self, other: &Self) -> bool {
        self.map.shares_root_with(&other.map)
    }

    /// The values only one of `self` and `other` holds, in ascending order,
    /// each with whether `self` holds it. Shared subtrees are skipped, as in
    /// [`PersistentMap::diff`], so for sets derived from one another the
    /// walk is proportional to the changed paths.
    pub(crate) fn diff<'a>(&'a self, other: &'a Self) -> impl Iterator<Item = (&'a T, bool)> + 'a {
        self.map
            .diff(&other.map)
            .map(|(value, left, _)| (value, left.is_some()))
    }
}

pub(crate) struct OwnedSetValues<T> {
    next: Option<Arc<Node<T, ()>>>,
    stack: Vec<Arc<Node<T, ()>>>,
}
impl<T: Clone> Iterator for OwnedSetValues<T> {
    type Item = T;
    fn next(&mut self) -> Option<T> {
        while let Some(node) = self.next.take() {
            record_persistent_work(1);
            self.next = node.left.clone();
            self.stack.push(node);
        }
        let node = self.stack.pop()?;
        self.next = node.right.clone();
        Some((*node.key).clone())
    }
}

/// A node of a persistent AVL tree: its entry, its children and its height,
/// and how a node is built from them. A tree that keeps a summary per
/// subtree computes it in `make`, so the shared balancing code below serves
/// every such tree.
pub(crate) trait AvlNode: Sized {
    type Key;
    type Value;
    fn key(&self) -> &Arc<Self::Key>;
    fn value(&self) -> &Arc<Self::Value>;
    fn left(&self) -> &Option<Arc<Self>>;
    fn right(&self) -> &Option<Arc<Self>>;
    fn height(&self) -> u16;
    fn make(
        key: Arc<Self::Key>,
        value: Arc<Self::Value>,
        left: Option<Arc<Self>>,
        right: Option<Arc<Self>>,
    ) -> Arc<Self>;

    fn with_children(
        self: Arc<Self>,
        left: Option<Arc<Self>>,
        right: Option<Arc<Self>>,
    ) -> Arc<Self> {
        Self::make(self.key().clone(), self.value().clone(), left, right)
    }
}

impl<K, V> AvlNode for Node<K, V> {
    type Key = K;
    type Value = V;
    fn key(&self) -> &Arc<K> {
        &self.key
    }
    fn value(&self) -> &Arc<V> {
        &self.value
    }
    fn left(&self) -> &Option<Arc<Self>> {
        &self.left
    }
    fn right(&self) -> &Option<Arc<Self>> {
        &self.right
    }
    fn height(&self) -> u16 {
        self.height
    }
    fn make(
        key: Arc<K>,
        value: Arc<V>,
        left: Option<Arc<Self>>,
        right: Option<Arc<Self>>,
    ) -> Arc<Self> {
        make_node(key, value, left, right)
    }

    fn with_children(
        mut self: Arc<Self>,
        left: Option<Arc<Self>>,
        right: Option<Arc<Self>>,
    ) -> Arc<Self> {
        // A single rotation often promotes a node just built on the updated path.
        // Reuse its allocation only when no snapshot or weak index refers to it.
        if let Some(node) = Arc::get_mut(&mut self) {
            record_persistent_work(1);
            *node = build_node(node.key.clone(), node.value.clone(), left, right);
            return self;
        }
        make_node(self.key.clone(), self.value.clone(), left, right)
    }
}

pub(crate) fn node_height<N: AvlNode>(node: Option<&Arc<N>>) -> u16 {
    node.map_or(0, |node| node.height())
}

pub(crate) fn balance_node<N: AvlNode>(
    key: Arc<N::Key>,
    value: Arc<N::Value>,
    left: Option<Arc<N>>,
    right: Option<Arc<N>>,
) -> Arc<N> {
    let left_height = node_height(left.as_ref());
    let right_height = node_height(right.as_ref());
    if left_height > right_height + 1 {
        let left_node = left.expect("left-heavy node has a left child");
        if node_height(left_node.left().as_ref()) >= node_height(left_node.right().as_ref()) {
            let new_right = N::make(key, value, left_node.right().clone(), right);
            let outer = left_node.left().clone();
            return left_node.with_children(outer, Some(new_right));
        }
        let middle = left_node
            .right()
            .as_ref()
            .expect("left-right-heavy node has a middle child");
        let new_left = N::make(
            left_node.key().clone(),
            left_node.value().clone(),
            left_node.left().clone(),
            middle.left().clone(),
        );
        let new_right = N::make(key, value, middle.right().clone(), right);
        return N::make(
            middle.key().clone(),
            middle.value().clone(),
            Some(new_left),
            Some(new_right),
        );
    }
    if right_height > left_height + 1 {
        let right_node = right.expect("right-heavy node has a right child");
        if node_height(right_node.right().as_ref()) >= node_height(right_node.left().as_ref()) {
            let new_left = N::make(key, value, left, right_node.left().clone());
            let outer = right_node.right().clone();
            return right_node.with_children(Some(new_left), outer);
        }
        let middle = right_node
            .left()
            .as_ref()
            .expect("right-left-heavy node has a middle child");
        let new_left = N::make(key, value, left, middle.left().clone());
        let new_right = N::make(
            right_node.key().clone(),
            right_node.value().clone(),
            middle.right().clone(),
            right_node.right().clone(),
        );
        return N::make(
            middle.key().clone(),
            middle.value().clone(),
            Some(new_left),
            Some(new_right),
        );
    }
    N::make(key, value, left, right)
}

pub(crate) fn insert_node<N: AvlNode<Key: Ord>>(
    node: Option<&Arc<N>>,
    key: Arc<N::Key>,
    value: Arc<N::Value>,
) -> (Arc<N>, bool) {
    record_persistent_work(1);
    let Some(node) = node else {
        return (N::make(key, value, None, None), true);
    };
    match key.as_ref().cmp(node.key().as_ref()) {
        Ordering::Less => {
            let (left, inserted) = insert_node(node.left().as_ref(), key, value);
            (
                balance_node(
                    node.key().clone(),
                    node.value().clone(),
                    Some(left),
                    node.right().clone(),
                ),
                inserted,
            )
        }
        Ordering::Equal => (
            N::make(key, value, node.left().clone(), node.right().clone()),
            false,
        ),
        Ordering::Greater => {
            let (right, inserted) = insert_node(node.right().as_ref(), key, value);
            (
                balance_node(
                    node.key().clone(),
                    node.value().clone(),
                    node.left().clone(),
                    Some(right),
                ),
                inserted,
            )
        }
    }
}

pub(crate) fn remove_leftmost<N: AvlNode<Key: Ord>>(
    node: &Arc<N>,
) -> (Option<Arc<N>>, Arc<N::Key>, Arc<N::Value>) {
    record_persistent_work(1);
    let Some(left) = node.left().as_ref() else {
        return (
            node.right().clone(),
            node.key().clone(),
            node.value().clone(),
        );
    };
    let (new_left, key, value) = remove_leftmost(left);
    (
        Some(balance_node(
            node.key().clone(),
            node.value().clone(),
            new_left,
            node.right().clone(),
        )),
        key,
        value,
    )
}

pub(crate) fn remove_node<N: AvlNode<Key: Ord>>(
    node: Option<&Arc<N>>,
    key: &N::Key,
) -> (Option<Arc<N>>, bool) {
    record_persistent_work(1);
    let Some(node) = node else {
        return (None, false);
    };
    match key.cmp(node.key().as_ref()) {
        Ordering::Less => {
            let (left, removed) = remove_node(node.left().as_ref(), key);
            if !removed {
                return (Some(node.clone()), false);
            }
            (
                Some(balance_node(
                    node.key().clone(),
                    node.value().clone(),
                    left,
                    node.right().clone(),
                )),
                true,
            )
        }
        Ordering::Greater => {
            let (right, removed) = remove_node(node.right().as_ref(), key);
            if !removed {
                return (Some(node.clone()), false);
            }
            (
                Some(balance_node(
                    node.key().clone(),
                    node.value().clone(),
                    node.left().clone(),
                    right,
                )),
                true,
            )
        }
        Ordering::Equal => match (node.left(), node.right()) {
            (None, _) => (node.right().clone(), true),
            (_, None) => (node.left().clone(), true),
            (Some(_), Some(right)) => {
                let (new_right, successor_key, successor_value) = remove_leftmost(right);
                (
                    Some(balance_node(
                        successor_key,
                        successor_value,
                        node.left().clone(),
                        new_right,
                    )),
                    true,
                )
            }
        },
    }
}

// A shared ancestor makes its entire subtree observable by another snapshot,
// even when an individual child has a single strong reference. Descend only
// through exclusive links. Arc::get_mut also protects weak memo identities.
impl<K: Ord, V> Node<K, V> {
    fn insert_mut(link: &mut Option<Arc<Self>>, key: Arc<K>, value: Arc<V>) -> bool {
        let Some(node) = link.as_mut().and_then(Arc::get_mut) else {
            let (root, inserted) = insert_node(link.as_ref(), key, value);
            *link = Some(root);
            return inserted;
        };
        record_persistent_work(1);
        let inserted = match key.cmp(&node.key) {
            Ordering::Less => Self::insert_mut(&mut node.left, key, value),
            Ordering::Greater => Self::insert_mut(&mut node.right, key, value),
            Ordering::Equal => {
                node.key = key;
                node.value = value;
                false
            }
        };
        if inserted {
            node.rebalance();
        }
        inserted
    }

    fn remove_mut(link: &mut Option<Arc<Self>>, key: &K) -> bool {
        let Some(node) = link.as_mut().and_then(Arc::get_mut) else {
            let (root, removed) = remove_node(link.as_ref(), key);
            if removed {
                *link = root;
            }
            return removed;
        };
        record_persistent_work(1);
        let removed = match key.cmp(&node.key) {
            Ordering::Less => Self::remove_mut(&mut node.left, key),
            Ordering::Greater => Self::remove_mut(&mut node.right, key),
            Ordering::Equal => {
                if node.left.is_none() || node.right.is_none() {
                    *link = node.left.take().or_else(|| node.right.take());
                    return true;
                }
                (node.key, node.value) = Self::pop_first(&mut node.right);
                true
            }
        };
        if removed {
            node.rebalance();
        }
        removed
    }

    fn pop_first(link: &mut Option<Arc<Self>>) -> (Arc<K>, Arc<V>) {
        let root = link.as_mut().expect("successor subtree");
        let Some(node) = Arc::get_mut(root) else {
            let (rest, key, value) = remove_leftmost(root);
            *link = rest;
            return (key, value);
        };
        record_persistent_work(1);
        if node.left.is_none() {
            let first = (node.key.clone(), node.value.clone());
            *link = node.right.take();
            return first;
        }
        let first = Self::pop_first(&mut node.left);
        node.rebalance();
        first
    }
}

impl<K, V> Node<K, V> {
    fn refresh(&mut self) {
        record_persistent_work(1);
        self.height = 1 + node_height(self.left.as_ref()).max(node_height(self.right.as_ref()));
        #[cfg(any(test, feature = "test-support"))]
        {
            self.subtree_len = 1
                + self.left.as_ref().map_or(0, |n| n.subtree_len)
                + self.right.as_ref().map_or(0, |n| n.subtree_len);
        }
    }

    fn skew(&self) -> i32 {
        i32::from(node_height(self.left.as_ref())) - i32::from(node_height(self.right.as_ref()))
    }

    fn rebalance(&mut self) {
        let skew = self.skew();
        if skew > 1 {
            let left = self.left.as_mut().unwrap();
            if left.skew() < 0 {
                Self::rotation_node(left).rotate_left();
            }
            self.rotate_right();
        } else if skew < -1 {
            let right = self.right.as_mut().unwrap();
            if right.skew() > 0 {
                Self::rotation_node(right).rotate_right();
            }
            self.rotate_left();
        } else {
            self.refresh();
        }
    }

    // Removal can promote a sibling shared with another snapshot. make_mut
    // clones shared nodes and detaches weak memo entries on otherwise unique ones.
    fn rotation_node(link: &mut Arc<Self>) -> &mut Self {
        #[cfg(any(test, feature = "test-support"))]
        if Arc::get_mut(link).is_none() {
            NODE_ALLOCATIONS.with(|n| n.set(n.get() + 1));
        }
        Arc::make_mut(link)
    }

    fn rotate_left(&mut self) {
        let mut right = self.right.take().unwrap();
        let demoted = Self::rotation_node(&mut right);
        std::mem::swap(self, demoted);
        demoted.right = self.left.take();
        demoted.refresh();
        self.left = Some(right);
        self.refresh();
    }

    fn rotate_right(&mut self) {
        let mut left = self.left.take().unwrap();
        let demoted = Self::rotation_node(&mut left);
        std::mem::swap(self, demoted);
        demoted.left = self.right.take();
        demoted.refresh();
        self.right = Some(left);
        self.refresh();
    }
}

// Rotations during removal may promote a sibling still in another snapshot.
impl<K, V> Clone for Node<K, V> {
    fn clone(&self) -> Self {
        build_node(
            self.key.clone(),
            self.value.clone(),
            self.left.clone(),
            self.right.clone(),
        )
    }
}

fn make_node<K, V>(
    key: Arc<K>,
    value: Arc<V>,
    left: Option<Arc<Node<K, V>>>,
    right: Option<Arc<Node<K, V>>>,
) -> Arc<Node<K, V>> {
    record_persistent_work(1);
    #[cfg(any(test, feature = "test-support"))]
    NODE_ALLOCATIONS.with(|allocations| allocations.set(allocations.get() + 1));
    Arc::new(build_node(key, value, left, right))
}

fn build_node<K, V>(
    key: Arc<K>,
    value: Arc<V>,
    left: Option<Arc<Node<K, V>>>,
    right: Option<Arc<Node<K, V>>>,
) -> Node<K, V> {
    Node {
        key,
        value,
        height: 1 + node_height(left.as_ref()).max(node_height(right.as_ref())),
        #[cfg(any(test, feature = "test-support"))]
        subtree_len: 1
            + left.as_ref().map_or(0, |node| node.subtree_len)
            + right.as_ref().map_or(0, |node| node.subtree_len),
        left,
        right,
    }
}

#[cfg(any(test, feature = "test-support"))]
pub fn persistent_node_allocations() -> usize {
    NODE_ALLOCATIONS.with(std::cell::Cell::get)
}

#[cfg(any(test, feature = "test-support"))]
pub fn measure_persistent_work<R>(operation: impl FnOnce() -> R) -> (R, usize) {
    let before = PERSISTENT_WORK.with(std::cell::Cell::get);
    let result = operation();
    let after = PERSISTENT_WORK.with(std::cell::Cell::get);
    (result, after.saturating_sub(before))
}

#[cfg(test)]
#[path = "scaling_tests/persistent.rs"]
mod scaling_tests;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rotation_preserves_shared_and_memoized_siblings() {
        let mut map: PersistentMap<_, _> = [(2, 100), (1, 1), (4, 4), (3, 3), (5, 5)]
            .into_iter()
            .collect();
        let snapshot = map.clone();
        let mut memo = PersistentMapMaxMemo::new(|v: &usize| Some(*v));
        assert_eq!(memo.maximum(&map), Some(100));
        // Copy the left path, then rotate through the untouched right sibling.
        map.insert(1, 101);
        assert_eq!(memo.maximum(&snapshot), Some(100));
        map.remove(&1);
        assert_eq!(memo.maximum(&map), Some(100));
        assert_eq!(snapshot.get(&1), Some(&1));
        assert_eq!(snapshot.len(), 5);

        // With just weak memo entries left, a rotation must still detach
        // the old sibling identity before changing its cached maximum.
        let mut map = snapshot;
        map.insert(1, 101);
        map.remove(&1);
        assert_eq!(memo.maximum(&map), Some(100));
        map.insert(1, 101);
        assert_eq!(memo.maximum(&map), Some(101));
        map.remove(&1);
        assert_eq!(memo.maximum(&map), Some(100));
    }

    #[test]
    fn mutable_updates_agree_with_path_copying_across_forks() {
        fn compare(a: Option<&Node<u32, u32>>, b: Option<&Node<u32, u32>>) {
            match (a, b) {
                (None, None) => (),
                (Some(a), Some(b)) => {
                    assert_eq!(
                        (&a.key, &a.value, a.height, a.subtree_len),
                        (&b.key, &b.value, b.height, b.subtree_len)
                    );
                    assert!(a.skew().abs() <= 1);
                    compare(a.left.as_deref(), b.left.as_deref());
                    compare(a.right.as_deref(), b.right.as_deref());
                }
                _ => panic!("different tree shapes"),
            }
        }
        let mut actual = PersistentMap::default();
        let mut expected = PersistentMap::default();
        let mut seed = 17u32;
        for round in 0..256 {
            let snapshot = actual.clone();
            let old = expected.clone();
            for _ in 0..32 {
                seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
                let key = (seed >> 16) % 200;
                if seed & 1 == 0 {
                    actual.insert(key, seed);
                    expected = expected.with_inserted(key, seed);
                } else {
                    actual.remove(&key);
                    expected = expected.without_key(&key);
                }
                assert_eq!(actual.len(), expected.len());
                compare(actual.root.as_deref(), expected.root.as_deref());
            }
            compare(snapshot.root.as_deref(), old.root.as_deref());
            if round % 5 == 0 {
                actual = snapshot;
                expected = old;
            }
        }
    }

    #[test]
    fn ordinal_lookup_tracks_rotations_removals_and_forks() {
        let mut root = PersistentMap::default();
        for key in (0..200).map(|n| (n * 37) % 200) {
            root.insert(key, key * 2);
        }
        let mut child = root.clone();
        for key in (0..200).step_by(3) {
            child.remove(&key);
        }
        for key in 200..240 {
            child.insert(key, key * 2);
        }
        for map in [&root, &child] {
            for (index, pair) in map.iter().enumerate() {
                assert_eq!(map.get_index(index), Some(pair));
            }
            assert_eq!(map.get_index(map.len()), None);
        }
        assert_eq!(root.len(), 200);
        assert!(PersistentMap::<u32, u32>::default().get_index(0).is_none());
    }

    fn expected_diff(
        left: &std::collections::BTreeMap<u32, u32>,
        right: &std::collections::BTreeMap<u32, u32>,
    ) -> Vec<(u32, Option<u32>, Option<u32>)> {
        left.keys()
            .chain(right.keys())
            .collect::<std::collections::BTreeSet<_>>()
            .into_iter()
            .map(|key| (*key, left.get(key).copied(), right.get(key).copied()))
            .filter(|(_, left, right)| left != right)
            .collect()
    }

    #[test]
    fn diff_reports_exactly_the_differing_entries_of_derived_maps() {
        let mut base = PersistentMap::default();
        let mut base_model = std::collections::BTreeMap::new();
        for key in 0..200u32 {
            base.insert(key * 3, key);
            base_model.insert(key * 3, key);
        }
        // Each side derives from the base by its own inserts, overwrites
        // (some with an equal value) and removals, and both rebalance.
        let edit = |seed: u32| {
            let mut map = base.clone();
            let mut model = base_model.clone();
            for step in 0..40u32 {
                let key = (step * 37 + seed * 11) % 650;
                match (step + seed) % 4 {
                    0 => {
                        map.insert(key, step);
                        model.insert(key, step);
                    }
                    1 => {
                        map.remove(&key);
                        model.remove(&key);
                    }
                    2 => {
                        if let Some(value) = model.get(&key).copied() {
                            map.insert(key, value);
                        }
                    }
                    _ => {
                        map.insert(key + 1, seed);
                        model.insert(key + 1, seed);
                    }
                }
            }
            (map, model)
        };
        let (left, left_model) = edit(1);
        let (right, right_model) = edit(2);
        for (one, one_model, other, other_model) in [
            (&left, &left_model, &right, &right_model),
            (&base, &base_model, &left, &left_model),
            (
                &right,
                &right_model,
                &PersistentMap::default(),
                &Default::default(),
            ),
        ] {
            let actual = one
                .diff(other)
                .map(|(key, left, right)| (*key, left.copied(), right.copied()))
                .collect::<Vec<_>>();
            assert_eq!(actual, expected_diff(one_model, other_model));
            assert_eq!(one == other, one_model == other_model);
        }
        assert!(left.diff(&left.clone()).next().is_none());
    }

    #[test]
    fn diff_of_one_change_walks_one_path() {
        let mut base = PersistentMap::default();
        for key in 0..4096u32 {
            base.insert(key, key);
        }
        let changed = base.with_inserted(1234, 0);
        let (differences, work) =
            measure_persistent_work(|| base.diff(&changed).collect::<Vec<_>>().len());
        assert_eq!(differences, 1);
        // The changed path on each side, not the 4096 entries.
        assert!(work <= 4 * 13, "a one-key diff opened {work} subtrees");
    }

    /// A set diff names each value only one side holds, with its side, and
    /// walks only the changed paths: a loop exit merging the compositions
    /// its incoming context stated reads the few added since, not all of
    /// them.
    #[test]
    fn set_diff_names_each_side_and_walks_the_changed_paths() {
        let base = (0..4096u32).fold(PersistentSet::default(), |set, value| set.with_value(value));
        let changed = base.without_value(&7).with_value(5000);
        let (differences, work) = measure_persistent_work(|| {
            base.diff(&changed)
                .map(|(v, left)| (*v, left))
                .collect::<Vec<_>>()
        });
        assert_eq!(differences, vec![(7, true), (5000, false)]);
        assert!(
            work <= 8 * 13,
            "a two-value set diff opened {work} subtrees"
        );
    }

    #[test]
    fn persistent_map_forks_and_updates_scale_logarithmically() {
        for size in [16_u32, 64, 256, 1024, 4096] {
            let mut map = PersistentMap::default();
            for key in 0..size {
                map = map.with_inserted(key, key * 2);
            }
            let ancestor = map.clone();
            assert!(map.shares_root_with(&ancestor));

            let before = persistent_node_allocations();
            map = map.with_inserted(size, size * 2);
            let allocations = persistent_node_allocations() - before;
            let logarithmic_height = (u32::BITS - size.leading_zeros()) as usize;
            let allocation_bound = 4 * logarithmic_height + 8;
            assert!(
                allocations <= allocation_bound,
                "size {size} local insertion allocated {allocations} map nodes (bound {allocation_bound})"
            );
            assert_eq!(ancestor.get(&size), None);
            assert_eq!(map.get(&size), Some(&(size * 2)));
            assert_eq!(
                map.iter()
                    .map(|(key, value)| (*key, *value))
                    .collect::<Vec<_>>(),
                (0..=size).map(|key| (key, key * 2)).collect::<Vec<_>>()
            );

            let before_update = persistent_node_allocations();
            let updated = map.with_inserted(size, 7);
            let update_allocations = persistent_node_allocations() - before_update;
            assert!(update_allocations <= allocation_bound);
            assert_eq!(map.get(&size), Some(&(size * 2)));
            assert_eq!(updated.get(&size), Some(&7));
        }
    }

    #[test]
    fn persistent_map_removal_preserves_ancestor_and_avl_order() {
        for size in [16_u32, 64, 256, 1024, 4096] {
            let mut map = PersistentMap::default();
            for key in 0..size {
                map = map.with_inserted(key, key * 2);
            }
            let ancestor = map.clone();
            let removed_key = size / 2;
            let before = persistent_node_allocations();
            map = map.without_key(&removed_key);
            let allocations = persistent_node_allocations() - before;
            let logarithmic_height = (u32::BITS - size.leading_zeros()) as usize;
            let allocation_bound = 8 * logarithmic_height + 8;
            assert!(
                allocations <= allocation_bound,
                "size {size} removal allocated {allocations} nodes (bound {allocation_bound})"
            );
            assert_eq!(ancestor.get(&removed_key), Some(&(removed_key * 2)));
            assert_eq!(map.get(&removed_key), None);
            assert_eq!(ancestor.len(), size as usize);
            assert_eq!(map.len(), size as usize - 1);
            assert!(map.iter().map(|(key, _)| *key).is_sorted());

            let unchanged = map.without_key(&u32::MAX);
            assert!(unchanged.shares_root_with(&map));
            assert_eq!(unchanged.len(), map.len());
        }
    }
}
