//! Where the caller's pointers lie from each other. An equality at a constant
//! distance, `x == b + 4`, joins two offset classes in a union-find with
//! distances, so each pointer has one exact place from its root.
use super::*;

#[derive(Clone, Default)]
pub(super) struct PointerPlaces {
    /// The root of a class, and its distance from it. A root has no link.
    links: PersistentMap<u64, (u64, i128)>,
    members: PersistentMap<u64, PersistentMap<u64, i128>>,
    /// How many ranges `coverage_ranges` files under each root.
    ranges: PersistentMap<u64, usize>,
}

impl PointerPlaces {
    pub(super) fn place(&self, class: u64) -> (u64, i128) {
        self.links.get(&class).copied().unwrap_or((class, 0))
    }

    /// Count a range filed under `root`, so that a join moves the smaller side.
    pub(super) fn count_range(&mut self, root: u64) {
        let count = self.ranges.get(&root).copied().unwrap_or(0) + 1;
        self.ranges.insert(root, count);
    }

    /// Join two classes, `left` at `distance` past `right`. The smaller side
    /// moves. Returns the root that moved, the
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
            members + ranges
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
        if let Some(from) = self.ranges.get(&moved).copied() {
            let count = self.ranges.get(&kept).copied().unwrap_or(0) + from;
            self.ranges.remove(&moved);
            self.ranges.insert(kept, count);
        }
        Some((moved, kept, shift))
    }

    /// The class `moved` is now the class `kept`. Returns what `join` does.
    pub(super) fn merge(&mut self, moved: u64, kept: u64) -> Option<(u64, u64, i128)> {
        (self.links.contains_key(&moved)
            || self.members.contains_key(&moved)
            || self.ranges.contains_key(&moved))
        .then(|| self.join(moved, kept, 0))
        .flatten()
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
        if let Some(joined) = self.pointer_places.join(left, right, distance) {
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
            if place.terms.len() <= 1
                && !rest.is_constant()
                && let Some((part, distance)) = split_constant(&place)
            {
                // The indices of the two sides cancel.
                let class = self.class_of(&pointer);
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
}
