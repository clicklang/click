//! Variable-sized types are hash-consed. Only a live handle owns the key
//! (and therefore its children). A pool never owns a declaration or a term.
//! A key has exactly one pool, shared across threads. Its fingerprint selects
//! a bucket; equality inside the bucket is always exact.
use crate::id_hash::{FingerprintHasher, U64Map};
use std::cmp::Ordering;
use std::collections::VecDeque;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, Mutex, Weak};

pub(super) trait Key: 'static + Eq + Hash + Sized {
    fn pool() -> &'static Mutex<Pool<Self>>;
}

struct Entry<K> {
    fingerprint: u64,
    key: K,
}

pub(super) struct Interned<K>(Arc<Entry<K>>);

impl<K: Key> Interned<K> {
    pub(super) fn new(key: K) -> Self {
        let mut state = FingerprintHasher::default();
        key.hash(&mut state);
        crate::instrumentation::record_deterministic_work(1);
        K::pool()
            .lock()
            .expect("type pool")
            .intern(state.finish(), key)
    }
}

impl<K: std::fmt::Debug> std::fmt::Debug for Interned<K> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.key.fmt(f)
    }
}

impl<K> Clone for Interned<K> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<K> std::ops::Deref for Interned<K> {
    type Target = K;

    fn deref(&self) -> &K {
        &self.0.key
    }
}

impl<K> PartialEq for Interned<K> {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl<K> Eq for Interned<K> {}

impl<K> Hash for Interned<K> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.fingerprint.hash(state);
    }
}

impl<K: Ord> PartialOrd for Interned<K> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<K: Ord> Ord for Interned<K> {
    fn cmp(&self, other: &Self) -> Ordering {
        if self == other {
            Ordering::Equal
        } else {
            self.0.key.cmp(&other.0.key)
        }
    }
}

pub(super) struct Pool<K> {
    buckets: U64Map<Vec<Weak<Entry<K>>>>,
    // One queue entry per bucket. Reap a bounded number on every insertion,
    // without visiting the rest of the type universe.
    cleanup: VecDeque<u64>,
}

impl<K> Default for Pool<K> {
    fn default() -> Self {
        Self {
            buckets: U64Map::default(),
            cleanup: VecDeque::new(),
        }
    }
}

impl<K: Eq> Pool<K> {
    fn intern(&mut self, fingerprint: u64, key: K) -> Interned<K> {
        for _ in 0..self.cleanup.len().min(4) {
            let hash = self.cleanup.pop_front().unwrap();
            let bucket = self.buckets.get_mut(&hash).unwrap();
            bucket.retain(|entry| entry.strong_count() != 0);
            if bucket.is_empty() {
                self.buckets.remove(&hash);
            } else {
                self.cleanup.push_back(hash);
            }
        }
        let bucket = self.buckets.entry(fingerprint).or_insert_with(|| {
            self.cleanup.push_back(fingerprint);
            Vec::new()
        });
        if let Some(entry) = bucket
            .iter()
            .filter_map(Weak::upgrade)
            .find(|entry| entry.key == key)
        {
            return Interned(entry);
        }
        let entry = Arc::new(Entry { fingerprint, key });
        bucket.push(Arc::downgrade(&entry));
        Interned(entry)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn collisions_compare_contents_and_dead_entries_release_children() {
        let mut pool = Pool::default();
        let right = pool.intern(3, Arc::new("right"));
        let left = pool.intern(3, Arc::new("left"));
        assert!(left < right);
        assert!(left == pool.intern(3, Arc::new("left")));
        let witness = Arc::downgrade(&left);
        drop(left);
        assert!(witness.upgrade().is_none());
        drop(right);
        let _other = pool.intern(4, Arc::new("other"));
        assert_eq!(pool.buckets.len(), 1);
        assert_eq!(pool.cleanup.len(), 1);
    }
}
