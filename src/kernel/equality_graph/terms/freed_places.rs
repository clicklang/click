//! Where the caller's pointers lie from each other, and the freed blocks among
//! them. An equality at a constant distance, `x == b + 4`, joins two offset
//! classes in a union-find with distances, so each pointer has one exact place
//! from its root, and the blocks freed under a root are ordered by place. An
//! equality at a distance that is not constant has no such place: each class
//! keeps a few of those, and says when it was given more.
use super::*;

/// How many equalities at a distance that is not constant a class keeps, and
/// how many terms each may add.
const VARIABLE_DISTANCES: usize = 4;

/// A place written from other pointers, and the distance from it to a pointer
/// of this class.
type Distance = (AffineOffset, AffineOffset);

#[derive(Clone, Default)]
pub(super) struct FreedPlaces {
    /// The root of a class, and its distance from it. A root has no link.
    links: PersistentMap<u64, (u64, i128)>,
    members: PersistentMap<u64, PersistentMap<u64, i128>>,
    freed: PersistentMap<u64, imbl::OrdMap<i128, Address>>,
    /// How many ranges `coverage_ranges` files under each root.
    ranges: PersistentMap<u64, usize>,
    /// `None` for a class that was given more than it keeps. An equality is one
    /// place, whatever order its sum was written in.
    variable: PersistentMap<u64, Option<Vec<Distance>>>,
}

impl FreedPlaces {
    pub(super) fn place(&self, class: u64) -> (u64, i128) {
        self.links.get(&class).copied().unwrap_or((class, 0))
    }

    /// Count a range filed under `root`, so that a join moves the smaller side.
    pub(super) fn count_range(&mut self, root: u64) {
        let count = self.ranges.get(&root).copied().unwrap_or(0) + 1;
        self.ranges.insert(root, count);
    }

    /// Join two classes, `left` at `distance` past `right`. The smaller side
    /// moves, with the blocks freed in it. Returns the root that moved, the
    /// root it moved to, and its distance past that one.
    fn join(&mut self, left: u64, right: u64, distance: i128) -> Option<(u64, u64, i128)> {
        let ((left, left_at), (right, right_at)) = (self.place(left), self.place(right));
        if left == right {
            return None;
        }
        let shift = right_at.checked_add(distance)?.checked_sub(left_at)?;
        let size = |root| {
            let members = self.members.get(&root).map_or(0, PersistentMap::len);
            let ranges = self.ranges.get(&root).copied().unwrap_or(0);
            members + ranges + self.freed.get(&root).map_or(0, imbl::OrdMap::len)
        };
        let (moved, kept, shift) = if size(left) <= size(right) {
            (left, right, shift)
        } else {
            (right, left, shift.checked_neg()?)
        };
        let mut members = self.members.get(&kept).cloned().unwrap_or_default();
        let from = self.members.get(&moved).cloned().unwrap_or_default();
        let from = from.iter().map(|(class, at)| (*class, *at));
        for (class, at) in from.chain([(moved, 0)]) {
            crate::instrumentation::record_deterministic_work(1);
            let at = at.saturating_add(shift);
            self.links.insert(class, (kept, at));
            members.insert(class, at);
        }
        self.members.remove(&moved);
        self.members.insert(kept, members);
        if let Some(from) = self.freed.get(&moved).cloned() {
            let mut freed = self.freed.get(&kept).cloned().unwrap_or_default();
            for (at, base) in from {
                crate::instrumentation::record_deterministic_work(1);
                freed.insert(at.saturating_add(shift), base);
            }
            self.freed.remove(&moved);
            self.freed.insert(kept, freed);
        }
        if let Some(from) = self.ranges.get(&moved).copied() {
            let count = self.ranges.get(&kept).copied().unwrap_or(0) + from;
            self.ranges.remove(&moved);
            self.ranges.insert(kept, count);
        }
        Some((moved, kept, shift))
    }

    fn keep_distance(&mut self, class: u64, distance: Distance) {
        let kept = self.variable.get(&class).cloned();
        let kept = kept
            .unwrap_or_else(|| Some(Vec::new()))
            .and_then(|mut kept| {
                if !kept.contains(&distance) {
                    kept.push(distance);
                }
                let few = |place: &AffineOffset| place.terms.len() <= VARIABLE_DISTANCES;
                (kept.len() <= VARIABLE_DISTANCES && kept.iter().all(|(place, _)| few(place)))
                    .then_some(kept)
            });
        self.variable.insert(class, kept);
    }

    /// The class `moved` is now the class `kept`. Returns what `join` does.
    pub(super) fn merge(&mut self, moved: u64, kept: u64) -> Option<(u64, u64, i128)> {
        let joined = if self.links.contains_key(&moved)
            || self.members.contains_key(&moved)
            || self.freed.contains_key(&moved)
            || self.ranges.contains_key(&moved)
        {
            self.join(moved, kept, 0)
        } else {
            None
        };
        match self.variable.get(&moved).cloned() {
            Some(Some(distances)) => {
                for distance in distances {
                    self.keep_distance(kept, distance);
                }
            }
            Some(None) => self.variable.insert(kept, None),
            None => return joined,
        }
        self.variable.remove(&moved);
        joined
    }
}

pub(super) fn is_sum(offset: &AddressOffset) -> bool {
    matches!(offset.view(), OffsetView::Add(..))
}

/// `offset` without its constant part, and that part.
pub(super) fn split_constant(offset: &AffineOffset) -> Option<(AddressOffset, i128)> {
    let mut variable = offset.clone();
    let constant = std::mem::take(&mut variable.constant);
    (!variable.is_constant()).then(|| Some((variable.to_offset_term()?, constant)))?
}

/// The pointer a sum adds to, which is written before the indices added to it,
/// and the rest of the sum.
pub(super) fn split_pointer(sum: &AddressOffset) -> Option<(AddressOffset, AffineOffset)> {
    let mut pending = vec![sum];
    let pointer = loop {
        crate::instrumentation::record_deterministic_work(1);
        let part = pending.pop()?;
        match part.view() {
            OffsetView::Add(left, right) => pending.extend([right, left]),
            OffsetView::Constant(_) => {}
            _ => break part,
        }
    };
    let rest = AffineOffset::of(sum)?.checked_sub(&AffineOffset::of(pointer)?)?;
    Some((pointer.clone(), rest))
}

impl TermClasses {
    pub(super) fn class_of(&mut self, offset: &AddressOffset) -> u64 {
        let id = self.intern(offset);
        self.root(id)
    }

    fn join_classes_places(&mut self, left: u64, right: u64, distance: i128) {
        if let Some(joined) = self.freed_places.join(left, right, distance) {
            for ranges in &mut self.coverage_ranges {
                ranges.merge_places(joined);
            }
        }
    }

    /// Keep the distance that `left == right` gives between two pointers.
    pub(super) fn relate_places(&mut self, left: &AddressOffset, right: &AddressOffset) {
        if !self.join_places(left, right) {
            return;
        }
        for (sum, other) in [(left, right), (right, left)] {
            let Some((pointer, rest)) = split_pointer(sum) else {
                continue;
            };
            let Some(place) = AffineOffset::of(other).and_then(|other| other.checked_sub(&rest))
            else {
                continue;
            };
            let class = self.class_of(&pointer);
            if place.terms.len() > 1 {
                let distance = (place, AffineOffset::default());
                self.freed_places.keep_distance(class, distance);
            } else if !rest.is_constant()
                && let Some((part, distance)) = split_constant(&place)
            {
                // The indices of the two sides cancel.
                let part = self.class_of(&part);
                self.join_classes_places(class, part, distance);
            }
        }
    }

    /// Join the two pointers' classes if their distance is constant. False if
    /// one side is not a pointer with a distance.
    fn join_places(&mut self, left: &AddressOffset, right: &AddressOffset) -> bool {
        let split = |sum| split_constant(&AffineOffset::of(sum)?);
        let (Some((left_part, left_at)), Some((right_part, right_at))) =
            (split(left), split(right))
        else {
            return false;
        };
        if left_part != right_part
            && let Some(distance) = right_at.checked_sub(left_at)
        {
            let classes = (self.class_of(&left_part), self.class_of(&right_part));
            self.join_classes_places(classes.0, classes.1, distance);
        }
        true
    }

    /// Relate the places of the pointers that comparisons found equal. This
    /// leaves the pointers two: equal numbers say nothing about their objects.
    /// A distance that is not constant is not kept, since a loop can compare a
    /// pointer with many places.
    pub(super) fn relate_compared_addresses(&mut self) {
        while let Some((left, right)) = self.compared_addresses.pop_front() {
            self.join_places(&left, &right);
        }
    }

    /// File the freed block at `base`, which starts at `place` among the
    /// caller's pointers.
    pub(in crate::kernel::equality_graph) fn file_freed_place(
        &mut self,
        place: &AddressOffset,
        base: &Address,
    ) {
        if let Some((part, constant)) =
            AffineOffset::of(place).and_then(|offset| split_constant(&offset))
        {
            let class = self.class_of(&part);
            let (root, at) = self.freed_places.place(class);
            let mut freed = self
                .freed_places
                .freed
                .get(&root)
                .cloned()
                .unwrap_or_default();
            freed.insert(at.saturating_add(constant), base.clone());
            self.freed_places.freed.insert(root, freed);
        }
        if let Some((pointer, rest)) = split_pointer(place)
            && !rest.is_constant()
            && let (Some(place), Some(back)) = (AffineOffset::of(place), rest.checked_negate())
        {
            let class = self.class_of(&pointer);
            self.freed_places.keep_distance(class, (place, back));
        }
    }

    /// The nearest freed block that starts at or before `offset` and the
    /// nearest that starts after it, each with `offset`'s distance from it.
    fn freed_beside(&mut self, offset: &AddressOffset) -> Vec<(Address, i128)> {
        let Some((part, constant)) =
            AffineOffset::of(offset).and_then(|offset| split_constant(&offset))
        else {
            return Vec::new();
        };
        let class = self.class_of(&part);
        let (root, at) = self.freed_places.place(class);
        let Some(freed) = self.freed_places.freed.get(&root) else {
            return Vec::new();
        };
        crate::instrumentation::record_deterministic_work(1);
        let at = at.saturating_add(constant);
        let after = freed.get_next(&at.saturating_add(1));
        let beside = freed.get_prev(&at).into_iter().chain(after);
        beside
            .map(|(start, base)| (base.clone(), at.saturating_sub(*start)))
            .collect()
    }

    /// Add the places in freed blocks that `offset`, one of the caller's
    /// pointers, is known to be. False if the pointer has more equalities at
    /// distances that are not constant than its class keeps.
    pub(in crate::kernel::equality_graph) fn push_freed_beside(
        &mut self,
        offset: &AddressOffset,
        spellings: &mut Vec<Address>,
    ) -> bool {
        self.relate_compared_addresses();
        let mut push = |beside: Vec<(Address, i128)>, rest: &AffineOffset| {
            spellings.extend(beside.into_iter().filter_map(|(base, distance)| {
                let rest = rest.checked_add(&AffineOffset::constant(distance))?;
                let place = AddressOffset::raw_add(base.offset.clone(), rest.to_offset_term()?);
                Some(base.with_offset(place))
            }));
        };
        push(self.freed_beside(offset), &AffineOffset::default());
        let mut parts = Vec::new();
        if let Some((part, constant)) =
            AffineOffset::of(offset).and_then(|offset| split_constant(&offset))
        {
            parts.push((part, AffineOffset::constant(constant)));
        }
        if let Some((pointer, rest)) = split_pointer(offset)
            && !rest.is_constant()
        {
            push(self.freed_beside(&pointer), &rest);
            parts.push((pointer, rest));
        }
        for (part, rest) in parts {
            let class = self.class_of(&part);
            match self.freed_places.variable.get(&class).cloned() {
                Some(Some(distances)) => {
                    for (place, distance) in distances {
                        let Some(end) = place
                            .checked_add(&distance)
                            .and_then(|end| end.checked_add(&rest))
                        else {
                            continue;
                        };
                        // Any term of the place may be the freed pointer.
                        let terms = place.terms.iter().map(|(atom, coefficient)| {
                            let mut term = AffineOffset::default();
                            term.terms.insert(atom.clone(), *coefficient);
                            term
                        });
                        for part in std::iter::once(place.clone()).chain(terms) {
                            if let Some(rest) = end.checked_sub(&part)
                                && let Some(part) = part.to_offset_term()
                            {
                                push(self.freed_beside(&part), &rest);
                            }
                        }
                    }
                }
                Some(None) => return false,
                None => {}
            }
        }
        true
    }
}
