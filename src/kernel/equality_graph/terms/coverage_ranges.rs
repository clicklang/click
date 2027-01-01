//! The coverage facts of opaque pointer bounds, by where their ranges lie.
//!
//! A pointer equality joins the bounds of its two sides, while the names of
//! the bounds owners stay in separate address classes. So one bounds class can
//! hold coverage stated under many names. This index files each fact under its
//! bounds class, then its block, then its place (`pointer_places`), and answers
//! with a fixed number of candidates. A candidate is a hint only:
//! `opaque_domain_covers` still decides whether it covers the access.
use super::pointer_places::{split_constant, split_pointer};
use super::*;
use crate::kernel::equality_graph::CanonicalPointer;
use crate::kernel::primitives::{AddressCoordinate, ReadIntervals};

/// What a coverage fact speaks of. Each kind is filed apart, so facts of one
/// never crowd out a candidate of another.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::kernel::equality_graph) enum CoverageKind {
    /// A pointer's own opaque bounds.
    Member,
    /// A range the pointer's whole block covers.
    BlockRange,
    /// Two positions the pointer's whole block contains.
    BlockPosition,
}

pub(super) const KINDS: usize = 3;

impl CoverageKind {
    const ALL: [Self; KINDS] = [Self::Member, Self::BlockRange, Self::BlockPosition];

    /// How many ranges of no constant length one place offers. A contract can
    /// state several positions of a block from one pointer, and their order is
    /// symbolic, so the place alone does not choose between a few of them.
    fn open_candidates(self) -> usize {
        match self {
            Self::Member => 1,
            Self::BlockRange | Self::BlockPosition => 8,
        }
    }
}

/// The representative of a block, and the root of the places a range's
/// symbolic part is related to. `None` for a start with no symbolic part.
type Spot = (AddressBase, Option<u64>);

/// A registered place: a block, the term of a start's symbolic part, and the
/// constant past it. Its spot follows later merges.
struct Place {
    block: AddressBase,
    part: Option<u64>,
    constant: i128,
}

/// The registered terms of one lookup. Reading them back changes nothing.
pub(in crate::kernel::equality_graph) struct CoverageQuery {
    owner: u64,
    bounds: u64,
    position: Place,
    anchors: Vec<Place>,
}

/// One filed fact. Its start is in its block representative's coordinates,
/// and `owner` is the registered address of the pointer it names.
#[derive(Clone)]
struct Filed {
    owner: u64,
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

    /// The nearest ranges of no constant length that start at or before `at`,
    /// at most `limit` of them.
    fn nearest_open(&self, at: i128, limit: usize) -> impl Iterator<Item = u64> {
        let first = self.open.get_less_than(&(at, u64::MAX));
        std::iter::successors(first, |last| self.open.get_less_than(last))
            .take(limit)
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
    /// Register the symbolic part of a canonical offset in `block`.
    fn register_place(&mut self, block: &AddressBase, offset: &AffineOffset) -> Place {
        let split = split_constant(offset);
        let (part, constant) = split.map_or((None, offset.constant), |(part, constant)| {
            (Some(self.intern(&part)), constant)
        });
        Place {
            block: block.clone(),
            part,
            constant,
        }
    }

    fn spot(&self, place: &Place) -> (Spot, i128) {
        let Some(part) = place.part else {
            return ((place.block.clone(), None), place.constant);
        };
        let (root, at) = self.pointer_places.place(self.root(part));
        let at = at.saturating_add(place.constant);
        ((place.block.clone(), Some(root)), at)
    }

    fn file_coverage(
        &mut self,
        kind: CoverageKind,
        class: u64,
        block: &AddressBase,
        order: u64,
        filed: Filed,
    ) {
        let place = self.register_place(block, &filed.start);
        let (spot, at) = self.spot(&place);
        // Registering the place can join the bounds class.
        let class = self.root(class);
        if let Some(place) = spot.1 {
            self.pointer_places.count_range(place);
        }
        let mut ranges = Ranges::default();
        ranges.insert(at, filed.length, order);
        let filing = &mut self.coverage_ranges[kind as usize];
        filing.facts.insert(order, filed);
        filing.add(class, spot, ranges, 0);
    }

    /// File a coverage fact under the class of the bounds `origin` names.
    /// Nothing is filed if its start has no canonical spelling.
    pub(in crate::kernel::equality_graph) fn admit_coverage_range(
        &mut self,
        kind: CoverageKind,
        (origin, owner): (&crate::kernel::Address, u64),
        [start, end]: [Option<CanonicalPointer>; 2],
        order: u64,
        source: &Arc<dyn PointerFactSource>,
    ) {
        let Some(start) = start else {
            return;
        };
        if self.coverage_ranges[kind as usize]
            .facts
            .contains_key(&order)
        {
            return;
        }
        let end = end.filter(|end| end.representative == start.representative);
        let length = end
            .as_ref()
            .and_then(|end| end.offset.constant_difference(&start.offset));
        // Two positions can be stated in either order.
        let (start, length) = match (end, length) {
            (Some(end), Some(length)) if length < 0 => (end, Some(-length)),
            (_, length) => (start, length),
        };
        let class = self.register_bounds_owner(origin);
        let filed = Filed {
            owner,
            source: source.clone(),
            start: start.offset,
            length,
        };
        self.file_coverage(kind, class, &start.representative, order, filed);
    }

    /// Two blocks became one, `moved` at `delta` past `kept`. A range whose
    /// coordinate overflows is no longer a candidate.
    pub(in crate::kernel::equality_graph) fn merge_coverage_blocks(
        &mut self,
        moved: &AddressBase,
        kept: &AddressBase,
        delta: &AffineOffset,
    ) {
        for kind in CoverageKind::ALL {
            self.merge_coverage_blocks_of(kind, moved, kept, delta);
        }
    }

    fn merge_coverage_blocks_of(
        &mut self,
        kind: CoverageKind,
        moved: &AddressBase,
        kept: &AddressBase,
        delta: &AffineOffset,
    ) {
        let Some(users) = self.coverage_ranges[kind as usize]
            .blocks
            .get(moved)
            .cloned()
        else {
            return;
        };
        for (class, place) in users.iter() {
            let spot = (moved.clone(), *place);
            let Some(ranges) = self.coverage_ranges[kind as usize].take(*class, &spot) else {
                continue;
            };
            for (_, _, order) in ranges.iter() {
                let Some(mut filed) = self.coverage_ranges[kind as usize]
                    .facts
                    .get(&order)
                    .cloned()
                else {
                    continue;
                };
                if let Some(start) = filed.start.checked_add(delta) {
                    filed.start = start;
                    self.file_coverage(kind, *class, kept, order, filed);
                }
            }
        }
    }

    /// Whether any range is filed under the registered bounds.
    pub(in crate::kernel::equality_graph) fn has_coverage(
        &self,
        kind: CoverageKind,
        bounds: u64,
    ) -> bool {
        self.coverage_ranges[kind as usize]
            .classes
            .contains_key(&self.root(bounds))
    }

    /// Register the places a lookup starts from: the position, and its
    /// anchors. Those are the pointer it is formed from, and the position
    /// without its symbolic part or without the indices added to its pointer,
    /// as `p[0..n]` does for `p[i]`.
    pub(in crate::kernel::equality_graph) fn prepare_coverage_query(
        &mut self,
        [owner, bounds]: [u64; 2],
        [operand, position]: [&CanonicalPointer; 2],
        written: &AddressOffset,
    ) -> CoverageQuery {
        let block = &position.representative;
        let mut anchors = vec![AffineOffset::constant(position.offset.constant)];
        if operand.representative == *block {
            anchors.push(operand.offset.clone());
        }
        anchors.extend(split_pointer(written).and_then(|(_, mut indices)| {
            indices.constant = 0;
            position.offset.checked_sub(&indices)
        }));
        CoverageQuery {
            owner,
            bounds,
            position: self.register_place(block, &position.offset),
            anchors: anchors
                .iter()
                .map(|anchor| self.register_place(block, anchor))
                .collect(),
        }
    }

    /// A fixed number of facts that may cover the `bytes` at the position: one of
    /// constant length around it, and the nearest that start at or before the
    /// position or one of its anchors. A member fact in the owner's own address
    /// class is left out. Reads only what the query registered.
    pub(in crate::kernel::equality_graph) fn coverage_candidates(
        &self,
        kind: CoverageKind,
        query: &CoverageQuery,
        bytes: u32,
    ) -> Vec<Arc<dyn PointerFactSource>> {
        crate::instrumentation::record_deterministic_work(1);
        let filing = &self.coverage_ranges[kind as usize];
        let Some(spots) = filing.classes.get(&self.root(query.bounds)) else {
            return Vec::new();
        };
        let (spot, at) = self.spot(&query.position);
        let mut facts = Vec::new();
        if let Some(ranges) = spots.get(&spot) {
            facts.extend(ranges.around(at, bytes));
            facts.extend(ranges.nearest_open(at, kind.open_candidates()));
        }
        for anchor in &query.anchors {
            let (other, at) = self.spot(anchor);
            if other != spot
                && let Some(ranges) = spots.get(&other)
            {
                facts.extend(ranges.nearest_open(at, kind.open_candidates()));
                facts.extend(ranges.nearest_closed(at));
            }
        }
        facts.sort_unstable();
        facts.dedup();
        let own = self.root(query.owner);
        facts
            .iter()
            .filter_map(|fact| {
                crate::instrumentation::record_deterministic_work(1);
                filing.facts.get(fact)
            })
            .filter(|filed| kind != CoverageKind::Member || self.root(filed.owner) != own)
            .map(|filed| filed.source.clone())
            .collect()
    }
}
