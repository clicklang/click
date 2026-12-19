//! Share the complete shallow key, including ordered child handles. The
//! fingerprint selects a bucket and never decides equality. Weak entries
//! cannot keep a proof session or its memory states alive.
use super::*;
use std::sync::{Mutex, OnceLock};

pub(super) type Table<N> = Mutex<HashMap<u64, Vec<Weak<Record<N>>>>>;
pub(crate) trait KeyNode: Eq + Hash + Sized + 'static {
    fn table() -> &'static Table<Self>;
    fn release(self);
    fn checked_match(&self) -> bool {
        false
    }
}
pub(crate) struct Record<N: KeyNode> {
    id: u64,
    fingerprint: u64,
    node: Option<N>,
    checked: bool,
}
pub(crate) struct Canonical<N: KeyNode>(Arc<Record<N>>);
impl<N: KeyNode> Clone for Canonical<N> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}
impl<N: KeyNode> fmt::Debug for Canonical<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Canonical").field(&self.0.id).finish()
    }
}
impl<N: KeyNode> PartialEq for Canonical<N> {
    fn eq(&self, b: &Self) -> bool {
        self.0.id == b.0.id
    }
}
impl<N: KeyNode> Eq for Canonical<N> {}
impl<N: KeyNode> PartialOrd for Canonical<N> {
    fn partial_cmp(&self, b: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(b))
    }
}
impl<N: KeyNode> Ord for Canonical<N> {
    fn cmp(&self, b: &Self) -> std::cmp::Ordering {
        self.0.id.cmp(&b.0.id)
    }
}
impl<N: KeyNode> Hash for Canonical<N> {
    fn hash<H: Hasher>(&self, h: &mut H) {
        // Some selectors retain only a fingerprint, not this key handle.
        // Keep that fingerprint stable after the last live key is dropped.
        self.0.fingerprint.hash(h)
    }
}
impl<N: KeyNode> Drop for Record<N> {
    fn drop(&mut self) {
        // A weak reference keeps the record allocation alive. Remove it
        // even when another thread is using the table, then release the
        // bucket lock before dropping any child.
        if let Ok(mut table) = N::table().lock()
            && let Some(bucket) = table.get_mut(&self.fingerprint)
        {
            bucket.retain(|entry| entry.strong_count() != 0);
            if bucket.is_empty() {
                table.remove(&self.fingerprint);
            }
        }
        self.node.take().expect("live key").release();
    }
}
impl<N: KeyNode> Canonical<N> {
    pub(super) fn new(node: N) -> Self {
        use std::sync::atomic::{AtomicU64, Ordering};
        static NEXT: AtomicU64 = AtomicU64::new(1);
        crate::instrumentation::record_deterministic_work(1);
        let mut hash = std::collections::hash_map::DefaultHasher::new();
        node.hash(&mut hash);
        let fingerprint = hash.finish();
        // A collision can race the last external reference to another
        // key. Keep each unsuccessful upgrade until after the lock guard
        // drops, so a last release can always acquire its own table.
        let mut collisions = Vec::new();
        let mut table = N::table().lock().expect("structural key interner");
        let bucket = table.entry(fingerprint).or_default();
        for record in bucket.iter().filter_map(Weak::upgrade) {
            if record.node.as_ref() == Some(&node) {
                return Self(record);
            }
            crate::instrumentation::record_deterministic_work(1);
            collisions.push(record);
        }
        bucket.retain(|entry| entry.strong_count() != 0);
        let checked = node.checked_match();
        let record = Arc::new(Record {
            id: NEXT
                .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
                .expect("structural key identity exhausted"),
            fingerprint,
            node: Some(node),
            checked,
        });
        bucket.push(Arc::downgrade(&record));
        Self(record)
    }
    pub(super) fn node(&self) -> &N {
        self.0.node.as_ref().expect("live key")
    }
    pub(super) fn requires_checked_match(&self) -> bool {
        self.0.checked
    }
}

macro_rules! canonical {
    ($node:ty $(, $checked:ident)?) => {
        impl KeyNode for $node {
            fn table() -> &'static Table<Self> {
                static TABLE: OnceLock<Table<$node>> = OnceLock::new();
                TABLE.get_or_init(Default::default)
            }
            fn release(self) {
                thread_local! {
                    static RELEASED: std::cell::RefCell<Option<Vec<$node>>> =
                        const { std::cell::RefCell::new(None) };
                }
                crate::kernel::primitives::structure::release_node(&RELEASED, self);
            }
            $(fn checked_match(&self) -> bool {
                self.$checked()
            })?
        }
    };
}
canonical!(AlphaConditionKey);
canonical!(AlphaAlgebraicKey);
canonical!(AlphaProgramValueKey);
canonical!(AlphaIntegerNode);
canonical!(AlphaMachineKey);
canonical!(AlphaPointerOffsetNode);
canonical!(MemoryErasedAddressOffsetNode, requires_checked_match);

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(PartialEq, Eq)]
    struct Collision(u64);
    impl Hash for Collision {
        fn hash<H: Hasher>(&self, h: &mut H) {
            0u8.hash(h)
        }
    }
    canonical!(Collision);

    #[derive(PartialEq, Eq, Hash)]
    struct Link(Option<Canonical<Link>>);
    canonical!(Link);

    #[test]
    fn releasing_a_deep_key_releases_every_child_on_a_bounded_stack() {
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let first = Canonical::new(Link(None));
                let tail = Arc::downgrade(&first.0);
                let last = (0..2048).fold(first, |child, _| Canonical::new(Link(Some(child))));
                assert!(tail.upgrade().is_some());
                drop(last);
                assert!(tail.upgrade().is_none());
                assert!(Link::table().lock().unwrap().is_empty());
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn a_fingerprint_collision_requires_comparing_the_complete_key() {
        let a = Canonical::new(Collision(3));
        let b = Canonical::new(Collision(9));
        assert_ne!(a, b);
        assert_eq!(a, Canonical::new(Collision(3)));
    }
}
