//! The unwritten objects of a memory, by address and by root pointer.
//!
//! All pointer parameters share one block, so the address order does not keep
//! the objects of one parameter together: `p + i` sorts among other sums, far
//! from `p`. The index by [`Address::object_base`] finds them without a visit
//! to any other pointer's. It is a function of the sizes, so equality, order
//! and hash read the sizes alone.

use super::offset_stem_and_constant;
use super::{Address, AddressOffset, BlockKeyed, HashedOrdMap, SymbolicMemory};
use std::collections::{BTreeMap, BTreeSet};
use std::hash::{Hash, Hasher};

#[derive(Clone, Debug, Default)]
pub(crate) struct UnwrittenObjects {
    sizes: HashedOrdMap<Address, u32>,
    /// Each key of `sizes` after its root pointer.
    by_root: imbl::OrdSet<(Address, Address)>,
}

impl UnwrittenObjects {
    pub(crate) fn as_map(&self) -> &HashedOrdMap<Address, u32> {
        &self.sizes
    }

    pub(crate) fn insert(&mut self, object: Address, size: u32) {
        if self.sizes.insert(object.clone(), size).is_none() {
            self.by_root.insert((object.object_base(), object));
        }
    }

    pub(crate) fn remove(&mut self, object: &Address) {
        if self.sizes.remove(object).is_some() {
            self.by_root.remove(&(object.object_base(), object.clone()));
        }
    }

    #[cfg(test)]
    pub(crate) fn clear(&mut self) {
        *self = Self::default();
    }

    /// The objects whose address is computed from `root`, with their sizes.
    /// Charges one work unit for each.
    pub(crate) fn rooted_at<'a>(
        &'a self,
        root: &'a Address,
    ) -> impl Iterator<Item = (&'a Address, u32)> + 'a {
        self.by_root
            .range((root.clone(), Address::first_key_of(&root.base))..)
            .take_while(move |(of, _)| of == root)
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
            .filter_map(|(_, object)| Some((object, *self.sizes.get(object)?)))
    }
}

/// The bytes some objects cover, looked up by the root pointer of the object
/// asked about: disjoint intervals by start, for each stem their addresses add
/// a constant to.
pub(crate) struct UnwrittenLines<'a> {
    objects: &'a UnwrittenObjects,
    roots: BTreeSet<Address>,
    lines: BTreeMap<Address, BTreeMap<i64, i64>>,
}

impl<'a> UnwrittenLines<'a> {
    pub(crate) fn of(objects: &'a UnwrittenObjects) -> Self {
        Self {
            objects,
            roots: BTreeSet::new(),
            lines: BTreeMap::new(),
        }
    }

    /// Whether the objects cover every byte of `object`. The first question
    /// about a root pointer visits the objects under it.
    pub(crate) fn cover(&mut self, object: &Address, size: u32) -> bool {
        let root = object.object_base();
        if !self.roots.contains(&root) {
            for (held, size) in self.objects.rooted_at(&root).filter(|(_, size)| *size != 0) {
                if let Some((line, start, end)) = place(held, size) {
                    join_interval(self.lines.entry(line).or_default(), start, end);
                }
            }
            self.roots.insert(root);
        }
        let Some((line, start, end)) = place(object, size) else {
            return false;
        };
        self.lines
            .get(&line)
            .and_then(|line| line.range(..=start).next_back())
            .is_some_and(|(_, covered_to)| end <= *covered_to)
    }
}

/// The line `object` lies on, and its first byte and end there.
fn place(object: &Address, size: u32) -> Option<(Address, i64, i64)> {
    let (stem, start) = offset_stem_and_constant(&object.offset);
    let stem = stem.cloned();
    let line = object.with_offset(stem.unwrap_or_else(|| AddressOffset::constant(0)));
    let end = match size {
        SymbolicMemory::UNBOUNDED_UNWRITTEN_SPAN => i64::MAX,
        size => start.checked_add(i64::from(size))?,
    };
    Some((line, start, end))
}

/// Adds one interval, joined with those it meets or touches. Each is removed
/// at most once.
fn join_interval(line: &mut BTreeMap<i64, i64>, mut start: i64, mut end: i64) {
    while let Some((&held_start, &held_end)) = line.range(..=end).next_back()
        && start <= held_end
    {
        line.remove(&held_start);
        start = start.min(held_start);
        end = end.max(held_end);
    }
    line.insert(start, end);
}

/// The sizes, read as before. Changing them goes through the methods above,
/// which keep the index.
impl std::ops::Deref for UnwrittenObjects {
    type Target = HashedOrdMap<Address, u32>;

    fn deref(&self) -> &Self::Target {
        &self.sizes
    }
}

impl FromIterator<(Address, u32)> for UnwrittenObjects {
    fn from_iter<I: IntoIterator<Item = (Address, u32)>>(objects: I) -> Self {
        let mut all = Self::default();
        for (object, size) in objects {
            all.insert(object, size);
        }
        all
    }
}

impl PartialEq for UnwrittenObjects {
    fn eq(&self, other: &Self) -> bool {
        self.sizes == other.sizes
    }
}

impl Eq for UnwrittenObjects {}

impl PartialOrd for UnwrittenObjects {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for UnwrittenObjects {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.sizes.cmp(&other.sizes)
    }
}

impl Hash for UnwrittenObjects {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.sizes.hash(state);
    }
}
