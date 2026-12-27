//! The coverage facts of opaque pointer bounds, by where their ranges lie.
//!
//! A pointer equality joins the bounds of its two sides, while the names of
//! the bounds owners stay in separate address classes. So one bounds class can
//! hold coverage stated under many names. This index files each fact under its
//! bounds class, then its block, then its place (`freed_places`), and answers
//! with a fixed number of candidates. A candidate is a hint only:
//! `opaque_domain_covers` still decides whether it covers the access.
use super::freed_places::{split_constant, split_pointer};
use super::*;
use crate::kernel::equality_graph::CanonicalPointer;
use crate::kernel::primitives::{AddressCoordinate, ReadIntervals};

/// The representative of a block, and the root of the places a range's
/// symbolic part is related to. `None` for a start with no symbolic part.
type Spot = (AddressBase, Option<u64>);

/// One filed fact. Its start is in its block representative's coordinates.
#[derive(Clone)]
struct Filed {
    source: Arc<dyn PointerFactSource>,
    start: AffineOffset,
    length: Option<i128>,
}

/// The ranges one bounds class covers at one spot.
#[derive(Clone, Default)]
struct Ranges {
    /// The ranges whose length is a constant.
    closed: ReadIntervals,
    /// The starts of the others.
    open: PersistentSet<(i128, u64)>,
}

fn coordinate(at: i128) -> AddressCoordinate {
    AddressCoordinate::new(AffineOffset::constant(at))
}

impl Ranges {
    fn len(&self) -> usize {
        self.closed.len() + self.open.len()
    }

    fn insert(&mut self, start: i128, length: Option<i128>, fact: u64) {
        crate::instrumentation::record_deterministic_work(1);
        match length {
            Some(length) => {
                let end = start.saturating_add(length);
                self.closed.insert(coordinate(start), coordinate(end), fact);
            }
            None => self.open = self.open.with_value((start, fact)),
        }
    }

    /// Each range's start, length and fact.
    fn iter(&self) -> impl Iterator<Item = (i128, Option<i128>, u64)> {
        let closed = self.closed.iter().map(|(start, end, fact)| {
            let start = start.offset().constant;
            (start, Some(end.offset().constant - start), fact)
        });
        closed.chain(self.open.iter().map(|(start, fact)| (*start, None, *fact)))
    }

    /// These ranges and `moved`, whose places are `shift` further on here.
    /// Inserts the smaller side.
    fn with(self, moved: Self, shift: i128) -> Self {
        let (mut larger, smaller, shift) = if shift != 0 || self.len() >= moved.len() {
            (self, moved, shift)
        } else {
            (moved, self, 0)
        };
        for (start, length, fact) in smaller.iter() {
            larger.insert(start.saturating_add(shift), length, fact);
        }
        larger
    }

    fn around(&self, at: i128, bytes: u32) -> Option<u64> {
        let end = at.saturating_add(bytes.into());
        self.closed
            .covering(&coordinate(at), &coordinate(end))
            .next()
    }

    /// The nearest range of no constant length that starts at or before `at`.
    fn nearest_open(&self, at: i128) -> Option<u64> {
        self.open
            .get_less_than(&(at, u64::MAX))
            .map(|(_, fact)| *fact)
    }

    fn nearest_closed(&self, at: i128) -> Option<u64> {
        let (_, fact) = self.closed.nearest_start(&coordinate(at))?;
        Some(fact)
    }
}

#[derive(Clone, Default)]
pub(super) struct CoverageRanges {
    classes: PersistentMap<u64, PersistentMap<Spot, Ranges>>,
    /// The bounds classes with a range in each block, and at each place.
    blocks: PersistentMap<AddressBase, PersistentSet<(u64, Option<u64>)>>,
    places: PersistentMap<u64, PersistentSet<(u64, AddressBase)>>,
    facts: PersistentMap<u64, Filed>,
}

fn with_member<K: Ord + Clone, T: Ord + Clone>(
    index: &mut PersistentMap<K, PersistentSet<T>>,
    key: &K,
    member: T,
) {
    let members = index.get(key).cloned().unwrap_or_default();
    index.insert(key.clone(), members.with_value(member));
}

fn without_member<K: Ord + Clone, T: Ord + Clone>(
    index: &mut PersistentMap<K, PersistentSet<T>>,
    key: &K,
    member: &T,
) {
    let Some(members) = index.get(key) else {
        return;
    };
    let members = members.without_value(member);
    if members.is_empty() {
        index.remove(key);
    } else {
        index.insert(key.clone(), members);
    }
}

impl CoverageRanges {
    /// Add `ranges`, `shift` further on, to what `class` has at `spot`.
    fn add(&mut self, class: u64, spot: Spot, ranges: Ranges, shift: i128) {
        let mut spots = self.classes.get(&class).cloned().unwrap_or_default();
        let kept = spots.get(&spot).cloned();
        with_member(&mut self.blocks, &spot.0, (class, spot.1));
        if let Some(place) = spot.1 {
            with_member(&mut self.places, &place, (class, spot.0.clone()));
        }
        spots.insert(spot, kept.unwrap_or_default().with(ranges, shift));
        self.classes.insert(class, spots);
    }

    fn take(&mut self, class: u64, spot: &Spot) -> Option<Ranges> {
        crate::instrumentation::record_deterministic_work(1);
        let mut spots = self.classes.get(&class)?.clone();
        let ranges = spots.get(spot)?.clone();
        spots.remove(spot);
        if spots.is_empty() {
            self.classes.remove(&class);
        } else {
            self.classes.insert(class, spots);
        }
        without_member(&mut self.blocks, &spot.0, &(class, spot.1));
        if let Some(place) = spot.1 {
            without_member(&mut self.places, &place, &(class, spot.0.clone()));
        }
        Some(ranges)
    }

    /// Two bounds classes became one.
    pub(super) fn merge_classes(&mut self, moved: u64, kept: u64) {
        let Some(spots) = self.classes.get(&moved).cloned() else {
            return;
        };
        for (spot, _) in spots.iter() {
            if let Some(ranges) = self.take(moved, spot) {
                self.add(kept, spot.clone(), ranges, 0);
            }
        }
    }

    /// Two roots of places became one, `moved` at `shift` past `kept`.
    pub(super) fn merge_places(&mut self, (moved, kept, shift): (u64, u64, i128)) {
        let Some(users) = self.places.get(&moved).cloned() else {
            return;
        };
        for (class, block) in users.iter() {
            if let Some(ranges) = self.take(*class, &(block.clone(), Some(moved))) {
                self.add(*class, (block.clone(), Some(kept)), ranges, shift);
            }
        }
    }
}

impl TermClasses {
    /// The spot of a canonical offset in `block`, and the place there.
    fn coverage_spot(&mut self, block: &AddressBase, offset: &AffineOffset) -> (Spot, i128) {
        let Some((part, constant)) = split_constant(offset) else {
            return ((block.clone(), None), offset.constant);
        };
        let class = self.class_of(&part);
        let (root, at) = self.freed_places.place(class);
        ((block.clone(), Some(root)), at.saturating_add(constant))
    }

    fn file_coverage(&mut self, class: u64, block: &AddressBase, order: u64, filed: Filed) {
        let (spot, at) = self.coverage_spot(block, &filed.start);
        // Finding the spot interns a term, which can join the bounds class.
        let class = self.root(class);
        if let Some(place) = spot.1 {
            self.freed_places.count_range(place);
        }
        let mut ranges = Ranges::default();
        ranges.insert(at, filed.length, order);
        self.coverage_ranges.facts.insert(order, filed);
        self.coverage_ranges.add(class, spot, ranges, 0);
    }

    /// File a coverage fact under the class of the bounds `origin` names.
    /// False if it is already here or its start has no canonical spelling.
    pub(in crate::kernel::equality_graph) fn admit_coverage_range(
        &mut self,
        origin: &crate::kernel::Address,
        [start, end]: [Option<CanonicalPointer>; 2],
        order: u64,
        source: &Arc<dyn PointerFactSource>,
    ) -> bool {
        let Some(start) = start else {
            return false;
        };
        if self.coverage_ranges.facts.contains_key(&order) {
            return false;
        }
        let length = end
            .filter(|end| end.representative == start.representative)
            .and_then(|end| end.offset.constant_difference(&start.offset));
        let class = self.bounds_owner_class(origin);
        let filed = Filed {
            source: source.clone(),
            start: start.offset,
            length,
        };
        self.file_coverage(class, &start.representative, order, filed);
        // A union moves the lighter class, so its ranges count.
        let class = self.root(class);
        self.class_links.set_weight(class, self.weight(class) + 1);
        true
    }

    /// Two blocks became one, `moved` at `delta` past `kept`. A range whose
    /// coordinate overflows is no longer a candidate.
    pub(in crate::kernel::equality_graph) fn merge_coverage_blocks(
        &mut self,
        moved: &AddressBase,
        kept: &AddressBase,
        delta: &AffineOffset,
    ) {
        let Some(users) = self.coverage_ranges.blocks.get(moved).cloned() else {
            return;
        };
        for (class, place) in users.iter() {
            let spot = (moved.clone(), *place);
            let Some(ranges) = self.coverage_ranges.take(*class, &spot) else {
                continue;
            };
            for (_, _, order) in ranges.iter() {
                let Some(mut filed) = self.coverage_ranges.facts.get(&order).cloned() else {
                    continue;
                };
                if let Some(start) = filed.start.checked_add(delta) {
                    filed.start = start;
                    self.file_coverage(*class, kept, order, filed);
                }
            }
        }
    }

    /// At most eight facts that may cover the `bytes` at `position`: one of
    /// constant length around it, and the nearest that starts at or before the
    /// position, the pointer it is formed from, or the position without its
    /// indices, as `p[0..n]` does for `p[i]`.
    pub(in crate::kernel::equality_graph) fn coverage_candidates(
        &mut self,
        origin: &crate::kernel::Address,
        [operand, position]: [&CanonicalPointer; 2],
        written: &AddressOffset,
        bytes: u32,
    ) -> Vec<Arc<dyn PointerFactSource>> {
        crate::instrumentation::record_deterministic_work(1);
        let class = self.bounds_owner_class(origin);
        if !self.coverage_ranges.classes.contains_key(&class) {
            return Vec::new();
        }
        let block = &position.representative;
        let mut anchors = vec![AffineOffset::constant(position.offset.constant)];
        if operand.representative == *block {
            anchors.push(operand.offset.clone());
        }
        // The position less the indices added to its pointer.
        anchors.extend(split_pointer(written).and_then(|(_, mut indices)| {
            indices.constant = 0;
            position.offset.checked_sub(&indices)
        }));
        let (spot, at) = self.coverage_spot(block, &position.offset);
        let anchors = anchors
            .iter()
            .map(|anchor| self.coverage_spot(block, anchor))
            .collect::<Vec<_>>();
        let class = self.root(class);
        let Some(spots) = self.coverage_ranges.classes.get(&class) else {
            return Vec::new();
        };
        let mut facts = Vec::new();
        if let Some(ranges) = spots.get(&spot) {
            facts.extend(ranges.around(at, bytes));
            facts.extend(ranges.nearest_open(at));
        }
        for (other, at) in anchors {
            if other != spot
                && let Some(ranges) = spots.get(&other)
            {
                facts.extend(ranges.nearest_open(at));
                facts.extend(ranges.nearest_closed(at));
            }
        }
        facts.sort_unstable();
        facts.dedup();
        facts
            .iter()
            .filter_map(|fact| self.coverage_ranges.facts.get(fact))
            .map(|filed| filed.source.clone())
            .collect()
    }
}
