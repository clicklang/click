//! The coverage facts of opaque pointer bounds, by where their ranges lie.
//!
//! A pointer equality joins the bounds of its two sides, while the names of
//! the bounds owners stay in separate address classes. So one bounds class can
//! hold coverage stated under many names. This index files each fact under its
//! bounds class, then its block's representative, then its affine coordinate,
//! and answers with a fixed number of candidates. A candidate is a hint only:
//! `opaque_domain_covers` still decides whether it covers the access.
use super::*;
use crate::kernel::equality_graph::CanonicalPointer;
use crate::kernel::primitives::{AddressCoordinate, ReadIntervals};

/// The ranges one bounds class covers in one block.
#[derive(Clone, Default)]
struct Ranges {
    /// The ranges whose length is a constant.
    closed: ReadIntervals,
    /// The starts of the others.
    open: PersistentSet<(AddressCoordinate, u64)>,
}

impl Ranges {
    fn len(&self) -> usize {
        self.closed.len() + self.open.len()
    }

    fn insert(&mut self, start: AffineOffset, end: Option<AffineOffset>, fact: u64) {
        crate::instrumentation::record_deterministic_work(1);
        let start = AddressCoordinate::new(start);
        match end {
            Some(end) => self.closed.insert(start, AddressCoordinate::new(end), fact),
            None => self.open = self.open.with_value((start, fact)),
        }
    }

    /// Every range, `delta` further on. One whose coordinate overflows has no
    /// place in the index and is no longer a candidate.
    fn add_to(&self, target: &mut Self, delta: &AffineOffset) {
        for (start, end, fact) in self.closed.iter() {
            if let (Some(start), Some(end)) = (
                start.offset().checked_add(delta),
                end.offset().checked_add(delta),
            ) {
                target.insert(start, Some(end), fact);
            }
        }
        for (start, fact) in self.open.iter() {
            if let Some(start) = start.offset().checked_add(delta) {
                target.insert(start, None, *fact);
            }
        }
    }

    /// Two sets of ranges in one block, by moving the smaller.
    fn join(self, other: Self) -> Self {
        let (mut larger, smaller) = if self.len() >= other.len() {
            (self, other)
        } else {
            (other, self)
        };
        smaller.add_to(&mut larger, &AffineOffset::default());
        larger
    }

    /// The nearest range of no constant length that starts at or before `at`
    /// and at a constant distance from it.
    fn nearest_open(&self, at: &AffineOffset) -> Option<u64> {
        let last = (AddressCoordinate::new(at.clone()), u64::MAX);
        let (start, fact) = self.open.get_less_than(&last)?;
        start.offset().constant_difference(at).map(|_| *fact)
    }

    fn nearest_closed(&self, at: &AffineOffset) -> Option<u64> {
        let (start, fact) = self
            .closed
            .nearest_start(&AddressCoordinate::new(at.clone()))?;
        start.offset().constant_difference(at).map(|_| fact)
    }
}

#[derive(Clone, Default)]
pub(super) struct CoverageRanges {
    classes: PersistentMap<u64, PersistentMap<AddressBase, Ranges>>,
    /// The bounds classes with a range in each block.
    blocks: PersistentMap<AddressBase, PersistentSet<u64>>,
    sources: PersistentMap<u64, Arc<dyn PointerFactSource>>,
}

impl CoverageRanges {
    fn store(&mut self, class: u64, block: &AddressBase, ranges: Ranges) {
        let mut blocks = self.classes.get(&class).cloned().unwrap_or_default();
        blocks.insert(block.clone(), ranges);
        self.classes.insert(class, blocks);
        let users = self.blocks.get(block).cloned().unwrap_or_default();
        self.blocks.insert(block.clone(), users.with_value(class));
    }

    fn ranges(&self, class: u64, block: &AddressBase) -> Option<&Ranges> {
        self.classes.get(&class)?.get(block)
    }

    /// Whether the fact is new here.
    fn admit(
        &mut self,
        class: u64,
        [start, end]: [Option<CanonicalPointer>; 2],
        order: u64,
        source: &Arc<dyn PointerFactSource>,
    ) -> bool {
        let Some(start) = start else {
            return false;
        };
        if self.sources.contains_key(&order) {
            return false;
        }
        let end = end
            .filter(|end| end.representative == start.representative)
            .filter(|end| end.offset.constant_difference(&start.offset).is_some())
            .map(|end| end.offset);
        self.sources.insert(order, source.clone());
        let mut ranges = self
            .ranges(class, &start.representative)
            .cloned()
            .unwrap_or_default();
        ranges.insert(start.offset, end, order);
        self.store(class, &start.representative, ranges);
        true
    }

    /// Two bounds classes became one.
    pub(super) fn merge_classes(&mut self, moved: u64, kept: u64) {
        let Some(blocks) = self.classes.get(&moved).cloned() else {
            return;
        };
        self.classes.remove(&moved);
        for (block, ranges) in blocks.iter() {
            crate::instrumentation::record_deterministic_work(1);
            if let Some(users) = self.blocks.get(block) {
                let users = users.without_value(&moved);
                self.blocks.insert(block.clone(), users);
            }
            let ranges = match self.ranges(kept, block) {
                Some(other) => ranges.clone().join(other.clone()),
                None => ranges.clone(),
            };
            self.store(kept, block, ranges);
        }
    }

    /// Two blocks became one, `moved` at `delta` past `kept`.
    fn merge_blocks(&mut self, moved: &AddressBase, kept: &AddressBase, delta: &AffineOffset) {
        let Some(users) = self.blocks.get(moved).cloned() else {
            return;
        };
        self.blocks.remove(moved);
        for class in users.iter() {
            let Some(mut blocks) = self.classes.get(class).cloned() else {
                continue;
            };
            let Some(ranges) = blocks.get(moved).cloned() else {
                continue;
            };
            blocks.remove(moved);
            self.classes.insert(*class, blocks);
            let mut shifted = Ranges::default();
            ranges.add_to(&mut shifted, delta);
            let ranges = match self.ranges(*class, kept) {
                Some(other) => shifted.join(other.clone()),
                None => shifted,
            };
            self.store(*class, kept, ranges);
        }
    }

    /// At most seven facts that may cover the `bytes` at `position`: one of
    /// constant length around it, and the nearest that starts at or before the
    /// position, the pointer it is formed from, or the position without its
    /// symbolic part, as `p[0..n]` does for `p[i]`.
    fn candidates(
        &self,
        class: u64,
        address: &CanonicalPointer,
        position: &CanonicalPointer,
        bytes: u32,
    ) -> Vec<Arc<dyn PointerFactSource>> {
        crate::instrumentation::record_deterministic_work(1);
        let Some(ranges) = self.ranges(class, &position.representative) else {
            return Vec::new();
        };
        let at = &position.offset;
        let mut facts = Vec::new();
        let end = at.checked_add(&AffineOffset::constant(bytes.into()));
        facts.extend(end.and_then(|end| {
            ranges
                .closed
                .covering(
                    &AddressCoordinate::new(at.clone()),
                    &AddressCoordinate::new(end),
                )
                .next()
        }));
        facts.extend(ranges.nearest_open(at));
        let origin = AffineOffset::constant(at.constant);
        let operand =
            (address.representative == position.representative).then_some(&address.offset);
        for anchor in operand.into_iter().chain([&origin]) {
            if anchor.constant_difference(at).is_none() {
                facts.extend(ranges.nearest_open(anchor));
                facts.extend(ranges.nearest_closed(anchor));
            }
        }
        facts.sort_unstable();
        facts.dedup();
        facts
            .iter()
            .filter_map(|fact| self.sources.get(fact).cloned())
            .collect()
    }
}

impl TermClasses {
    /// File a coverage fact under the class of the bounds `origin` names.
    pub(in crate::kernel::equality_graph) fn admit_coverage_range(
        &mut self,
        origin: &crate::kernel::Address,
        extent: [Option<CanonicalPointer>; 2],
        order: u64,
        source: &Arc<dyn PointerFactSource>,
    ) -> bool {
        let class = self.bounds_owner_class(origin);
        let new = self.coverage_ranges.admit(class, extent, order, source);
        if new {
            // A union moves the lighter class, so its ranges count.
            self.class_links.set_weight(class, self.weight(class) + 1);
        }
        new
    }

    pub(in crate::kernel::equality_graph) fn merge_coverage_blocks(
        &mut self,
        moved: &AddressBase,
        kept: &AddressBase,
        delta: &AffineOffset,
    ) {
        self.coverage_ranges.merge_blocks(moved, kept, delta);
    }

    pub(in crate::kernel::equality_graph) fn coverage_candidates(
        &mut self,
        origin: &crate::kernel::Address,
        address: &CanonicalPointer,
        position: &CanonicalPointer,
        bytes: u32,
    ) -> Vec<Arc<dyn PointerFactSource>> {
        let class = self.bounds_owner_class(origin);
        self.coverage_ranges
            .candidates(class, address, position, bytes)
    }
}
