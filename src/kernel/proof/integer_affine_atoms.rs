//! Opaque atoms used by the checked mathematical-Integer affine fragment.
//!
//! Range folds are not expanded by affine normalization.  They are leaves
//! whose identity is recomputed from the checked, state-aware alpha key
//! for the complete fold term.  The interner below only uses the key's
//! fingerprint to select a bucket; equality within a bucket always compares
//! the retained exact key.  This keeps a hash collision from merging two
//! proof atoms while keeping the hot affine map keyed by a compact id.

use super::fact_keys::{IntegerFoldAlphaKey, integer_fold_alpha_key};
use crate::kernel::SharedIntegerTerm;
use std::collections::{HashMap, VecDeque};
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, Mutex, OnceLock, Weak};

/// The exact canonical identity for one live fold atom.
///
/// The key remains behind the `Arc` so that compact affine ordering never
/// compares a deep fold tree.  It also prevents a compact-id collision from
/// becoming a proof collision: two records with the same fingerprint receive
/// different ids unless their exact keys compare equal.
pub(crate) struct IntegerFoldAtomRecord {
    id: u64,
    /// The key's fingerprint, computed once when the record is interned.
    fingerprint: u64,
    key: IntegerFoldAlphaKey,
}

impl IntegerFoldAtomRecord {
    fn new(id: u64, fingerprint: u64, key: IntegerFoldAlphaKey) -> Self {
        Self {
            id,
            fingerprint,
            key,
        }
    }

    pub(crate) fn id(&self) -> u64 {
        self.id
    }

    pub(crate) fn fingerprint(&self) -> u64 {
        self.fingerprint
    }
}

impl fmt::Debug for IntegerFoldAtomRecord {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("IntegerFoldAtomRecord")
            .field("id", &self.id)
            .field("fingerprint", &self.fingerprint())
            .finish()
    }
}

/// An interned identity with the content fingerprint stored when it was
/// interned. Equality uses the id; order uses the fingerprint first, so it
/// does not depend on which session interned the identity first.
#[derive(Clone, Copy, Debug)]
pub(crate) struct AtomIdentity {
    pub(crate) id: u64,
    pub(crate) fingerprint: u64,
}

impl AtomIdentity {
    fn order(self, other: Self) -> std::cmp::Ordering {
        (self.fingerprint, self.id).cmp(&(other.fingerprint, other.id))
    }
}

/// A compact atom identity.  The fold variant retains its exact canonical
/// key in an `Arc`. Equality uses the unique id; order uses the content
/// fingerprint stored at interning, with the id breaking a collision.
#[derive(Clone)]
pub(crate) enum IntegerAffineAtom {
    Variable(crate::kernel::Variable),
    /// An exact machine observation. The atom owns its interned term: the
    /// interner reuses an id only while some holder keeps the term alive, so
    /// a claim that kept only the id could see the same term under a fresh
    /// id once it was read again.
    Machine(crate::kernel::SharedMachineIntegerTerm),
    Application(AtomIdentity),
    Fold(Arc<IntegerFoldAtomRecord>),
    /// A complete symbolic product, quotient, remainder, or conditional, keyed
    /// by shared DAG identity.
    Nonlinear(AtomIdentity),
}

impl IntegerAffineAtom {
    pub(crate) fn application(application: &crate::kernel::SharedPureApplication) -> Self {
        Self::Application(AtomIdentity {
            id: application.id(),
            fingerprint: application.fingerprint(),
        })
    }

    pub(crate) fn nonlinear(term: &SharedIntegerTerm) -> Self {
        Self::Nonlinear(AtomIdentity {
            id: term.id(),
            fingerprint: term.fingerprint(),
        })
    }
}

impl fmt::Debug for IntegerAffineAtom {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Variable(variable) => formatter.debug_tuple("Variable").field(variable).finish(),
            Self::Machine(term) => formatter.debug_tuple("Machine").field(&term.id()).finish(),
            Self::Application(identity) => formatter
                .debug_tuple("Application")
                .field(&identity.id)
                .finish(),
            Self::Nonlinear(identity) => formatter
                .debug_tuple("Nonlinear")
                .field(&identity.id)
                .finish(),
            Self::Fold(record) => formatter.debug_tuple("Fold").field(&record.id()).finish(),
        }
    }
}

impl PartialEq for IntegerAffineAtom {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Variable(left), Self::Variable(right)) => left == right,
            (Self::Machine(left), Self::Machine(right)) => left.id() == right.id(),
            (Self::Application(left), Self::Application(right)) => left.id == right.id,
            (Self::Fold(left), Self::Fold(right)) => left.id() == right.id(),
            (Self::Nonlinear(left), Self::Nonlinear(right)) => left.id == right.id,
            _ => false,
        }
    }
}

impl Eq for IntegerAffineAtom {}

impl Ord for IntegerAffineAtom {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        let tag = |atom: &Self| match atom {
            Self::Variable(_) => 0u8,
            Self::Machine(_) => 1,
            Self::Application(_) => 2,
            Self::Fold(_) => 3,
            Self::Nonlinear(_) => 4,
        };
        match tag(self).cmp(&tag(other)) {
            Ordering::Equal => match (self, other) {
                (Self::Variable(left), Self::Variable(right)) => left.cmp(right),
                (Self::Machine(left), Self::Machine(right)) => {
                    (left.fingerprint(), left.id()).cmp(&(right.fingerprint(), right.id()))
                }
                (Self::Application(left), Self::Application(right)) => left.order(*right),
                (Self::Fold(left), Self::Fold(right)) => {
                    (left.fingerprint(), left.id()).cmp(&(right.fingerprint(), right.id()))
                }
                (Self::Nonlinear(left), Self::Nonlinear(right)) => left.order(*right),
                _ => unreachable!("atom tags already match"),
            },
            ordering => ordering,
        }
    }
}

impl PartialOrd for IntegerAffineAtom {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Hash for IntegerAffineAtom {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self {
            Self::Variable(variable) => {
                0u8.hash(state);
                variable.hash(state);
            }
            Self::Machine(term) => {
                1u8.hash(state);
                term.id().hash(state);
            }
            Self::Application(identity) => {
                2u8.hash(state);
                identity.id.hash(state);
            }
            Self::Nonlinear(identity) => {
                4u8.hash(state);
                identity.id.hash(state);
            }
            Self::Fold(record) => {
                3u8.hash(state);
                record.id().hash(state);
            }
        }
    }
}

struct IntegerFoldAtomInterner {
    buckets: HashMap<u64, Vec<Weak<IntegerFoldAtomRecord>>>,
    cleanup: VecDeque<(u64, usize)>,
    next_id: u64,
}

static INTEGER_FOLD_ATOM_INTERNER: OnceLock<Mutex<IntegerFoldAtomInterner>> = OnceLock::new();

fn interner() -> &'static Mutex<IntegerFoldAtomInterner> {
    INTEGER_FOLD_ATOM_INTERNER.get_or_init(|| {
        Mutex::new(IntegerFoldAtomInterner {
            buckets: HashMap::new(),
            cleanup: VecDeque::new(),
            next_id: 0,
        })
    })
}

impl IntegerFoldAtomInterner {
    fn clean_some(&mut self) -> bool {
        let limit = self.cleanup.len().min(8);
        for _ in 0..limit {
            let Some((fingerprint, pointer)) = self.cleanup.pop_front() else {
                break;
            };
            let mut requeue = false;
            if let Some(bucket) = self.buckets.get_mut(&fingerprint) {
                let mut exhausted = false;
                bucket.retain(|candidate| {
                    if crate::instrumentation::deadline_exceeded_with_work(1) {
                        exhausted = true;
                        return true;
                    }
                    let live_target =
                        candidate.as_ptr() as usize == pointer && candidate.strong_count() != 0;
                    if live_target {
                        requeue = true;
                    }
                    candidate.as_ptr() as usize != pointer || candidate.strong_count() != 0
                });
                if exhausted {
                    self.cleanup.push_front((fingerprint, pointer));
                    return false;
                }
                if bucket.is_empty() {
                    self.buckets.remove(&fingerprint);
                }
            }
            if requeue {
                self.cleanup.push_back((fingerprint, pointer));
            }
        }
        true
    }

    fn intern(&mut self, key: IntegerFoldAlphaKey) -> Option<Arc<IntegerFoldAtomRecord>> {
        if !self.clean_some() {
            return None;
        }
        // The state-aware key accounts for its complete canonical graph
        // before hashing. This includes nested machine payloads and pointer
        // states, so a deep key cannot hide behind a unit charge here.
        let fingerprint = key.checked_fingerprint()?;
        if let Some(bucket) = self.buckets.get(&fingerprint) {
            for candidate in bucket {
                let Some(record) = candidate.upgrade() else {
                    continue;
                };
                // Fingerprints only select this bucket. Exact equality is
                // separately checked and charged by the retained key API.
                if record.key.checked_eq(&key)? {
                    return Some(record);
                }
            }
        }
        let id = self.next_id;
        self.next_id = self
            .next_id
            .checked_add(1)
            .expect("Integer affine fold atom identity exhausted");
        let record = Arc::new(IntegerFoldAtomRecord::new(id, fingerprint, key));
        self.buckets
            .entry(fingerprint)
            .or_default()
            .push(Arc::downgrade(&record));
        self.cleanup
            .push_back((fingerprint, Arc::as_ptr(&record) as usize));
        Some(record)
    }
}

/// Recompute and intern the exact checked identity of one RangeFold term.
///
/// The caller must supply the complete shared term captured from the checked
/// proof state.  In particular, a caller-provided node id or fingerprint is
/// never accepted as a substitute for this kernel recomputation.
pub(crate) fn intern_integer_fold_atom(
    term: &SharedIntegerTerm,
) -> Option<Arc<IntegerFoldAtomRecord>> {
    intern_integer_fold_key(integer_fold_alpha_key(term)?)
}

pub(super) fn intern_integer_fold_key(
    key: IntegerFoldAlphaKey,
) -> Option<Arc<IntegerFoldAtomRecord>> {
    interner()
        .lock()
        .expect("Integer affine fold atom interner lock poisoned")
        .intern(key)
}

#[cfg(test)]
mod tests {
    use super::{AtomIdentity, IntegerAffineAtom};
    use crate::kernel::{IntegerTerm, SharedIntegerTerm, Variable};

    fn nonlinear(id: u64, fingerprint: u64) -> IntegerAffineAtom {
        IntegerAffineAtom::Nonlinear(AtomIdentity { id, fingerprint })
    }

    #[test]
    fn atoms_with_one_fingerprint_are_distinct_and_ordered_by_id() {
        let (low, high, first) = (nonlinear(3, 7), nonlinear(5, 7), nonlinear(9, 1));
        assert_ne!(low, high);
        assert!(low < high);
        assert!(first < low, "the fingerprint orders before the id");
        assert_eq!(low.cmp(&nonlinear(3, 7)), std::cmp::Ordering::Equal);
    }

    #[test]
    fn atom_order_does_not_depend_on_interning_order() {
        let product = |left: u64, right: u64| -> SharedIntegerTerm {
            IntegerTerm::multiply(
                IntegerTerm::var(Variable(left)),
                IntegerTerm::var(Variable(right)),
            )
            .into()
        };
        let order = |first_xy: bool| {
            let (xy, zw) = if first_xy {
                let xy = product(871_201, 871_202);
                (xy, product(871_203, 871_204))
            } else {
                let zw = product(871_203, 871_204);
                (product(871_201, 871_202), zw)
            };
            IntegerAffineAtom::nonlinear(&xy).cmp(&IntegerAffineAtom::nonlinear(&zw))
        };
        assert_eq!(order(true), order(false));
    }
}
