//! Difference logic over the path's integer facts: a persistent graph of
//! constraints `x - y <= c` with a constant interval on every node, extended
//! fact by fact and queried by reading bounds and edges.
//!
//! Nodes are `(domain, term)` pairs whose values are mathematical integers,
//! so values of different widths can be related. A constant is never a node:
//! a bound `x <= 4` narrows `x`'s interval instead of joining `x` to a node
//! `4`, so facts about unrelated values never meet at a shared constant. A
//! term `x + k` is linked to `x` only once `x`'s interval shows the sum
//! cannot wrap in its domain.
//!
//! Insertion checks the new edge for a negative cycle among the nodes it
//! reaches, then propagates intervals from the edge's endpoints. Its work
//! is the component the edge joins, not the graph. A query compares stored
//! intervals and, between two nodes, reads the shortest path inside the
//! source's component. Every answer follows from the inserted facts by
//! difference logic; a contradictory graph answers only that an overflow is
//! absent, which holds vacuously on a dead path.
//!
//! See "Condition decisions in simple checking" in
//! `docs/internals/verification-efficiency.md`.

use crate::kernel::MachineIntegerType;
use crate::kernel::integer_exclusions::ExcludedIntegers;
use crate::kernel::machine_integer::{
    Relation,
    comparison::{comparison_field_view, directed_machine_comparison, native_comparison_view},
};
use crate::kernel::{Address, AddressOffset, KernelTerm, StoredConditionTerm};
use crate::kernel::{CompareRelation, OverflowOperation};
use crate::kernel::{MachineBinaryOp, MachineUnaryOp};
use crate::kernel::{OffsetTree, OffsetView};
use crate::persistent::PersistentMap;

mod operand_views;
use crate::kernel::MachineOperandView as V;
use crate::kernel::assumptions::checked_scalar_facts::ScalarOperandKey as OperandKey;
use operand_views::{
    constant_view, link_parts_view, narrow_cast_view, sign_flip_view, word_mask_view,
};

fn order_domain(format: MachineIntegerType) -> Option<Domain> {
    Some(match format {
        MachineIntegerType::Int32 => Domain::Int32,
        MachineIntegerType::UInt32 => Domain::UInt32,
        MachineIntegerType::Int64 => Domain::Int64,
        MachineIntegerType::UInt64 => Domain::UInt64,
        _ => return None,
    })
}

/// The integer domain a node's value ranges over.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Domain {
    Int32,
    Int64,
    UInt64,
    /// A 32-bit word read as unsigned. Its node is paired with the word's
    /// `Int32` node (`readings`).
    UInt32,
    /// An 8- or 16-bit value of its own format, whose range is the
    /// format's. A narrow value is ordered through its 32-bit widening,
    /// which links to it here ([`link_parts`]).
    Narrow(MachineIntegerType),
}

impl Domain {
    fn range(self) -> (i128, i128) {
        match self {
            Domain::Int32 => (i128::from(i32::MIN), i128::from(i32::MAX)),
            Domain::Int64 => (i128::from(i64::MIN), i128::from(i64::MAX)),
            Domain::UInt64 => (0, i128::from(u64::MAX)),
            Domain::UInt32 => (0, i128::from(u32::MAX)),
            Domain::Narrow(format) => {
                let bits = format.bits();
                if format.is_signed() {
                    (-(1 << (bits - 1)), (1 << (bits - 1)) - 1)
                } else {
                    (0, (1 << bits) - 1)
                }
            }
        }
    }
}

type NodeId = u32;

/// `2^32`, the distance between a negative 32-bit word's signed and
/// unsigned readings.
const UNSIGNED32_MODULUS: i128 = 1 << 32;

/// A value as `node + offset`, or the constant `offset` when `node` is
/// `None`.
type Affine = (Option<NodeId>, i128);

/// A link a node waits for: `node = base + offset` once `base`'s interval
/// shows the value stays in `domain` (and is non-negative, for a conversion
/// that keeps only non-negative values).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PendingLink {
    offset: i128,
    domain: Domain,
    nonnegative: bool,
}

#[derive(Clone, Default)]
pub(crate) struct DifferenceGraph {
    shared_queries: operand_views::cache::SharedQueryCache,
    /// Stable node/offset names justified when each operand is admitted.
    operand_affines: PersistentMap<(Domain, OperandKey), Affine>,
    domains: PersistentMap<NodeId, Domain>,
    /// Tightened intervals; a node absent here ranges over its domain.
    bounds: PersistentMap<NodeId, (i128, i128)>,
    /// `from -> to -> w`: `to - from <= w`, the least `w` inserted.
    out_edges: PersistentMap<NodeId, PersistentMap<NodeId, i128>>,
    in_edges: PersistentMap<NodeId, PersistentMap<NodeId, i128>>,
    /// `base -> node -> link`: links waiting on `base`'s interval.
    pending: PersistentMap<NodeId, PersistentMap<NodeId, PendingLink>>,
    /// `node -> base` for each conversion in `pending` that keeps only
    /// non-negative values: a bound on the converted word can settle the
    /// sign of its operand (`conversion_keeps_sign`).
    conversions: PersistentMap<NodeId, NodeId>,
    /// Excluded values by node. Tightening an interval jumps past a run
    /// touching an endpoint.
    excluded: PersistentMap<NodeId, ExcludedIntegers>,
    /// `node -> (x, t)` for each `t = x ^ MIN` whose sign case is still
    /// open, under both `x` and `t`: `t` is `x + MIN` when `x >= 0` and
    /// `x - MIN` when `x < 0`, so the sign of either decides the link.
    flips: PersistentMap<NodeId, (NodeId, NodeId)>,
    /// `node -> (s, u)` for each 32-bit word with an `Int32` node `s` and a
    /// `UInt32` node `u` whose sign case is still open, under both: `u` is
    /// `s` when `s >= 0` and `s + 2^32` when `s < 0`, so the sign of `s`, or
    /// which half of the unsigned range `u` lies in, decides the link.
    readings: PersistentMap<NodeId, (NodeId, NodeId)>,
    /// Nodes whose bound was not pushed along all their edges
    /// (`EDGE_LIMIT`): a neighbour's stored interval may miss it, so reads
    /// pull from these nodes.
    truncated: crate::persistent::PersistentSet<NodeId>,
    /// Each narrow integer cast's node and its operand's: `t ≡ v (mod m)`
    /// with `v` in the source type's range, linked as `t = v - k·m` once the
    /// two intervals leave one `k` (`resolve_casts`).
    cast_links: PersistentMap<NodeId, CastLink>,
    /// The casts waiting on each operand node.
    casts_of: PersistentMap<NodeId, crate::persistent::PersistentSet<NodeId>>,
    /// Known low bits of 64-bit values (`Residues`): alignment and tag
    /// facts such as `addr & 7 == 0`.
    residues: Residues,
    /// Pointer equality facts: a union-find over the pointer terms they
    /// name (`pointer_ids`, `pointer_parent`, `pointer_size`), with each
    /// class root's known-unequal pointers, so `p == null` and `q != null`
    /// give `p != q`.
    pointers: PointerClasses,
    /// Overflow conditions recorded false (`OverflowKey`).
    no_overflow: crate::persistent::PersistentSet<OverflowKey>,
    contradictory: bool,
    next: NodeId,
}

/// How many edges one bound's propagation, one cycle check, one path query
/// or one interval read follows, and how many waiting links one bound
/// examines. Past it the graph stays sound and answers less: a stored bound
/// is still true, only looser, and an unseen cycle leaves a dead path
/// undetected. A value many others are bounded by (an array length) then
/// costs the same however many there are.
pub(crate) const EDGE_LIMIT: usize = 32;

/// Charges and, in test builds, counts one unit of graph work.
fn charge() {
    crate::instrumentation::record_deterministic_work(1);
    #[cfg(test)]
    tests::GRAPH_WORK.with(|work| work.set(work.get() + 1));
}

impl DifferenceGraph {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    /// Whether the inserted facts contradict each other.
    #[cfg(test)]
    pub(crate) fn is_contradictory(&self) -> bool {
        self.contradictory
    }

    fn domain(&self, node: NodeId) -> Domain {
        *self.domains.get(&node).expect("a node has a domain")
    }

    fn interval(&self, node: NodeId) -> (i128, i128) {
        self.bounds
            .get(&node)
            .copied()
            .unwrap_or_else(|| self.domain(node).range())
    }

    /// `node`'s stored interval narrowed by one hop from neighbours whose
    /// bound the bounded propagation did not push to it (`truncated`):
    /// `node - p <= w` bounds `node <= hi(p) + w`, and `s - node <= w`
    /// bounds `node >= lo(s) - w`. With no truncated push it is the stored
    /// interval.
    fn read_interval(&self, node: NodeId) -> (i128, i128) {
        self.read_interval_observed(node, |_| {})
    }

    fn read_interval_observed(
        &self,
        node: NodeId,
        mut observe: impl FnMut(NodeId),
    ) -> (i128, i128) {
        observe(node);
        let (mut low, mut high) = self.interval(node);
        if self.truncated.is_empty() {
            return (low, high);
        }
        if let Some(edges) = self.in_edges.get(&node) {
            for (previous, weight) in edges.iter().take(EDGE_LIMIT) {
                charge();
                observe(*previous);
                if self.truncated.contains(previous) {
                    high = high.min(self.interval(*previous).1.saturating_add(*weight));
                }
            }
        }
        if let Some(edges) = self.out_edges.get(&node) {
            for (next, weight) in edges.iter().take(EDGE_LIMIT) {
                charge();
                observe(*next);
                if self.truncated.contains(next) {
                    low = low.max(self.interval(*next).0.saturating_sub(*weight));
                }
            }
        }
        (low, high)
    }

    fn affine_interval(&self, (node, offset): Affine) -> (i128, i128) {
        match node {
            None => (offset, offset),
            Some(node) => {
                let (low, high) = self.read_interval(node);
                (low + offset, high + offset)
            }
        }
    }

    /// Records a true or false condition fact. A fact difference logic does
    /// not express is ignored.
    pub(in crate::kernel) fn assume_stored_condition(
        &mut self,
        field: &crate::kernel::StoredConditionTerm,
        value: bool,
    ) {
        let producer = field.producer_view();
        if let Some((format, operation, operands)) = producer.overflow() {
            self.assume_overflow_operands(format, operation, operands, value);
            return;
        }

        let comparison = if let Some((format, relation, operands)) = producer.comparison() {
            // Use the same endpoints as decide_comparison_operands. An
            // observation can change the spelling of a read or pointer tag.
            if format.bits() >= 32 {
                let (relation, operands) = directed_machine_comparison(relation, operands, value);
                self.assume_comparison_operands(format, relation, operands);
                return;
            }
            comparison_field_view(producer, value)
        } else {
            native_comparison_view(producer, value)
        };
        if let Some(view) = comparison {
            if view.format.bits() < 32
                && view.relation == Relation::Equal
                && self.alias_equality_views(
                    view.format,
                    view.operands[0].operand_view(),
                    view.operands[1].operand_view(),
                )
            {
                return;
            }
            let view = view.widened().unwrap_or(view);
            self.assume_comparison_operands(
                view.format,
                view.relation,
                view.operands
                    .each_ref()
                    .map(|operand| operand.operand_view()),
            );
        } else if field.is_pointer_equality() {
            self.assume_condition(field, value);
        }
    }

    pub(in crate::kernel) fn assume_overflow_operands(
        &mut self,
        format: MachineIntegerType,
        operation: OverflowOperation,
        operands: [V<'_>; 2],
        value: bool,
    ) {
        if let Some(overflow) = GraphOverflow::new(format, operation, operands) {
            self.assume_overflow(overflow, value);
        }
    }

    pub(crate) fn assume_condition(&mut self, condition: &StoredConditionTerm, value: bool) {
        if let Some([a, b]) = condition.operand_view().written_pointer_values() {
            if value {
                self.assume_stored_condition(
                    &crate::kernel::StoredConditionTerm::address_equal(a.address(), b.address()),
                    true,
                );
            }
            return;
        }
        if let Some([a, b]) = condition.operand_view().written_address_operands() {
            if !self.pointers.assume(a, b, value) {
                self.contradictory = true;
            }
            return;
        }
        if let Some(equality) = offset_equality(condition) {
            self.assume_stored_condition(&equality, value);
        }
    }

    fn assume_comparison_operands(
        &mut self,
        format: MachineIntegerType,
        relation: Relation,
        [a, b]: [V<'_>; 2],
    ) {
        let Some(domain) = order_domain(format) else {
            return;
        };
        match relation {
            Relation::NotEqual => self.exclude_views(format, a, b),
            Relation::Equal => {
                if format.bits() == 64 {
                    self.residues.assume_equal_views(a, b);
                }
                if self.alias_equality_views(format, a, b) {
                    return;
                }
                for &domain in equality_domains(format) {
                    if self.contradictory {
                        return;
                    }
                    let a = self.affine_view(domain, a);
                    let b = self.affine_view(domain, b);
                    self.constrain(a, b, 0);
                    self.constrain(b, a, 0);
                }
            }
            Relation::Less | Relation::LessEqual => {
                if self.contradictory {
                    return;
                }
                let lower = self.affine_view(domain, a);
                let upper = self.affine_view(domain, b);
                self.constrain(upper, lower, -i128::from(relation == Relation::Less));
            }
        }
    }

    fn exclude_views(&mut self, format: MachineIntegerType, a: V<'_>, b: V<'_>) {
        for &domain in equality_domains(format) {
            let (term, value) = match (constant_view(domain, a), constant_view(domain, b)) {
                (None, Some(value)) => (a, value),
                (Some(value), None) => (b, value),
                _ => continue,
            };
            let (Some(node), offset) = self.affine_view(domain, term) else {
                continue;
            };
            self.exclude_value(node, value - offset);
        }
    }

    fn alias_equality_views(&mut self, format: MachineIntegerType, a: V<'_>, b: V<'_>) -> bool {
        let domains = equality_domains(format);
        let fresh = |graph: &Self, term| {
            domains.iter().all(|&domain| {
                constant_view(domain, term).is_none()
                    && link_parts_view(domain, term).is_none()
                    && !graph
                        .operand_affines
                        .contains_key(&(domain, operand_views::operand_key(domain, term)))
            })
        };
        let (new, existing) = if fresh(self, a) {
            (a, b)
        } else if fresh(self, b) {
            (b, a)
        } else {
            return false;
        };
        let targets = domains
            .iter()
            .map(|&domain| (domain, self.affine_view(domain, existing)))
            .collect::<Vec<_>>();
        if targets
            .iter()
            .any(|(_, (node, offset))| node.is_none() || *offset != 0)
        {
            return false;
        }
        for (domain, (node, _)) in targets {
            charge();
            let node = node.expect("checked above");
            self.invalidate_operand(domain, new);
            self.operand_affines.insert(
                (domain, operand_views::operand_key(domain, new)),
                (Some(node), 0),
            );
        }
        true
    }

    fn exclude_value(&mut self, node: NodeId, value: i128) {
        charge();
        let mut excluded = self.excluded.get(&node).cloned().unwrap_or_default();
        excluded.insert(value);
        self.excluded.insert(node, excluded);
        self.tighten(node, None, None);
    }

    /// Whether `node != value` was recorded.
    fn excludes(&self, node: NodeId, value: i128) -> bool {
        self.excluded
            .get(&node)
            .is_some_and(|excluded| excluded.containing(value).is_some())
    }

    /// `to - from <= weight`.
    fn constrain(&mut self, from: Affine, to: Affine, weight: i128) {
        // (to.node + to.offset) - (from.node + from.offset) <= weight
        let weight = weight - to.1 + from.1;
        match (from.0, to.0) {
            (None, None) => {
                if 0 > weight {
                    self.contradictory = true;
                }
            }
            (None, Some(to)) => self.tighten(to, None, Some(weight)),
            (Some(from), None) => self.tighten(from, Some(-weight), None),
            (Some(from), Some(to)) if from == to => {
                if weight < 0 {
                    self.contradictory = true;
                }
            }
            (Some(from), Some(to)) => self.add_edge(from, to, weight),
        }
    }

    fn add_edge(&mut self, from: NodeId, to: NodeId, weight: i128) {
        if self
            .out_edges
            .get(&from)
            .and_then(|edges| edges.get(&to))
            .is_some_and(|existing| *existing <= weight)
        {
            return;
        }
        // A path `to -> from` shorter than `-weight` closes a negative cycle.
        if self
            .shortest_from(to)
            .get(&from)
            .is_some_and(|distance| distance + weight < 0)
        {
            self.contradictory = true;
            return;
        }
        self.shared_queries
            .invalidate(operand_views::cache::Read::Node(from));
        self.shared_queries
            .invalidate(operand_views::cache::Read::Node(to));
        let out = self.out_edges.get(&from).cloned().unwrap_or_default();
        self.out_edges.insert(from, out.with_inserted(to, weight));
        let incoming = self.in_edges.get(&to).cloned().unwrap_or_default();
        self.in_edges
            .insert(to, incoming.with_inserted(from, weight));
        let (_, from_high) = self.interval(from);
        let (to_low, _) = self.interval(to);
        self.tighten(to, None, Some(from_high.saturating_add(weight)));
        self.tighten(from, Some(to_low.saturating_sub(weight)), None);
    }

    /// Narrows `node`'s interval and propagates along its edges: a lower
    /// upper bound flows forward (`m - n <= w` bounds `m <= hi(n) + w`), a
    /// higher lower bound backward (`n - p <= w` bounds `p >= lo(n) - w`).
    fn tighten(&mut self, node: NodeId, low: Option<i128>, high: Option<i128>) {
        let mut work = vec![(node, low, high)];
        // Edges this propagation may still follow (`EDGE_LIMIT`).
        let mut budget = EDGE_LIMIT;
        while let Some((node, low, high)) = work.pop() {
            if self.contradictory {
                return;
            }
            charge();
            let (old_low, old_high) = self.interval(node);
            let mut new_low = low.map_or(old_low, |low| low.max(old_low));
            let mut new_high = high.map_or(old_high, |high| high.min(old_high));
            if new_low <= new_high
                && let Some(excluded) = self.excluded.get(&node)
            {
                if let Some((_, end)) = excluded.containing(new_low) {
                    charge();
                    if end >= new_high {
                        self.contradictory = true;
                        return;
                    }
                    new_low = end + 1;
                }
                if let Some((start, _)) = excluded.containing(new_high) {
                    charge();
                    // The new lower bound is allowed, so this run starts
                    // strictly above it.
                    new_high = start - 1;
                }
            }
            if (new_low, new_high) == (old_low, old_high) {
                continue;
            }
            if new_low > new_high {
                self.contradictory = true;
                return;
            }
            self.bounds.insert(node, (new_low, new_high));
            self.shared_queries
                .invalidate(operand_views::cache::Read::Node(node));
            if new_high < old_high
                && let Some(edges) = self.out_edges.get(&node)
            {
                if edges.len() > budget {
                    if self.truncated.is_empty() {
                        self.shared_queries
                            .invalidate(operand_views::cache::Read::Truncation);
                    }
                    self.truncated = self.truncated.with_value(node);
                }
                for (next, weight) in edges.iter().take(budget) {
                    budget -= 1;
                    work.push((*next, None, Some(new_high.saturating_add(*weight))));
                }
            }
            if new_low > old_low
                && let Some(edges) = self.in_edges.get(&node)
            {
                if edges.len() > budget {
                    if self.truncated.is_empty() {
                        self.shared_queries
                            .invalidate(operand_views::cache::Read::Truncation);
                    }
                    self.truncated = self.truncated.with_value(node);
                }
                for (previous, weight) in edges.iter().take(budget) {
                    budget -= 1;
                    work.push((*previous, Some(new_low.saturating_sub(*weight)), None));
                }
            }
            self.resolve_conversion(node);
            self.resolve_pending(node);
            self.resolve_flip(node);
            self.resolve_reading(node);
            self.resolve_casts(node);
        }
    }

    /// Settles the sign case of the word `node` reads, as `Int32` and as
    /// `UInt32`, if either interval now decides it: a known sign of the
    /// signed reading links the two, and an unsigned reading below or above
    /// `2^31` bounds the signed one, whose tightening links them in turn.
    fn resolve_reading(&mut self, node: NodeId) {
        let Some((signed, unsigned)) = self.readings.get(&node).copied() else {
            return;
        };
        charge();
        let (signed_low, signed_high) = self.interval(signed);
        let offset = if signed_low >= 0 {
            Some(0)
        } else if signed_high < 0 {
            Some(UNSIGNED32_MODULUS)
        } else {
            None
        };
        if let Some(offset) = offset {
            self.readings.remove(&signed);
            self.readings.remove(&unsigned);
            // unsigned = signed + offset
            self.constrain((Some(signed), 0), (Some(unsigned), 0), offset);
            self.constrain((Some(unsigned), 0), (Some(signed), 0), -offset);
            return;
        }
        let (low, high) = self.interval(unsigned);
        if high <= i128::from(i32::MAX) {
            self.tighten(signed, Some(0), None);
        } else if low > i128::from(i32::MAX) {
            self.tighten(signed, None, Some(-1));
        }
    }

    /// Settles the sign case of the `x ^ MIN` pair `node` belongs to, if
    /// either side's interval now decides it: a known sign of `x` links `t`
    /// to `x`, and a known sign of `t` bounds `x`, whose tightening links
    /// them in turn.
    fn resolve_flip(&mut self, node: NodeId) {
        let Some((base, flipped)) = self.flips.get(&node).copied() else {
            return;
        };
        charge();
        let min = self.domain(flipped).range().0;
        let (base_low, base_high) = self.interval(base);
        let offset = if base_low >= 0 {
            Some(min)
        } else if base_high < 0 {
            Some(-min)
        } else {
            None
        };
        if let Some(offset) = offset {
            self.flips.remove(&base);
            self.flips.remove(&flipped);
            // flipped = base + offset
            self.constrain((Some(base), 0), (Some(flipped), 0), offset);
            self.constrain((Some(flipped), 0), (Some(base), 0), -offset);
            return;
        }
        let (low, high) = self.interval(flipped);
        if high < 0 {
            self.tighten(base, Some(0), None);
        } else if low >= 0 {
            self.tighten(base, None, Some(-1));
        }
    }

    /// Links each cast `node` belongs to, as operand or as cast, whose two
    /// intervals now leave a single multiple of the modulus between them.
    fn resolve_casts(&mut self, node: NodeId) {
        let mut casts: Vec<NodeId> = self
            .casts_of
            .get(&node)
            .map(|casts| casts.iter().copied().take(EDGE_LIMIT).collect())
            .unwrap_or_default();
        if self.cast_links.contains_key(&node) {
            casts.push(node);
        }
        for cast in casts {
            charge();
            let Some(link) = self.cast_links.get(&cast).copied() else {
                continue;
            };
            let (v_low, v_high) = self.interval(link.base);
            if v_low < link.source.0 || v_high > link.source.1 {
                continue;
            }
            let (t_low, t_high) = self.interval(cast);
            // v - t = k·m with both in their intervals.
            let k_low = -((t_high - v_low).div_euclid(link.modulus));
            let k_high = (v_high - t_low).div_euclid(link.modulus);
            if k_low != k_high {
                continue;
            }
            self.cast_links.remove(&cast);
            if let Some(waiting) = self.casts_of.get(&link.base).cloned() {
                let waiting = waiting.without_value(&cast);
                if waiting.is_empty() {
                    self.casts_of.remove(&link.base);
                } else {
                    self.casts_of.insert(link.base, waiting);
                }
            }
            // cast = base - k·m
            let offset = -k_low * link.modulus;
            self.constrain((Some(link.base), 0), (Some(cast), 0), offset);
            self.constrain((Some(cast), 0), (Some(link.base), 0), -offset);
        }
    }

    /// Settles the sign of the operand `node` converts, if `node`'s
    /// interval now decides it: tightening the operand's base adds the link.
    fn resolve_conversion(&mut self, node: NodeId) {
        let Some(base) = self.conversions.get(&node).copied() else {
            return;
        };
        charge();
        let link = self
            .pending
            .get(&base)
            .and_then(|waiting| waiting.get(&node))
            .copied();
        match link {
            Some(link) => {
                if conversion_keeps_sign(self.interval(base).0, link, self.interval(node).1) {
                    self.tighten(base, Some(-link.offset), None);
                }
            }
            None => self.conversions.remove(&node),
        }
    }

    /// Adds every link waiting on `base` whose value now provably stays in
    /// its domain.
    fn resolve_pending(&mut self, base: NodeId) {
        let Some(waiting) = self.pending.get(&base).cloned() else {
            return;
        };
        let (low, high) = self.interval(base);
        let mut remaining = waiting.clone();
        let mut linked = Vec::new();
        // The least value of `base` its converted words leave possible.
        let mut settled_low = low;
        for (node, link) in waiting.iter().take(EDGE_LIMIT) {
            charge();
            if link_fits((low, high), link.offset, link.domain, link.nonnegative) {
                remaining = remaining.without_key(node);
                linked.push((*node, link.offset));
            } else if conversion_keeps_sign(low, *link, self.interval(*node).1) {
                settled_low = settled_low.max(-link.offset);
            }
        }
        if remaining.is_empty() {
            self.pending.remove(&base);
        } else {
            self.pending.insert(base, remaining);
        }
        for (node, offset) in linked {
            // node = base + offset
            self.constrain((Some(base), 0), (Some(node), 0), offset);
            self.constrain((Some(node), 0), (Some(base), 0), -offset);
        }
        if settled_low > low {
            self.tighten(base, Some(settled_low), None);
        }
    }

    /// Shortest distances from `source` over at most `EDGE_LIMIT` edges it
    /// reaches (`distance[v]` bounds `v - source`). The caller has excluded
    /// negative cycles it could see, and the limit ends the relaxation in
    /// any case.
    fn shortest_from(&self, source: NodeId) -> std::collections::BTreeMap<NodeId, i128> {
        self.shortest_from_observed(source, |_| {})
    }

    fn shortest_from_observed(
        &self,
        source: NodeId,
        mut observe: impl FnMut(NodeId),
    ) -> std::collections::BTreeMap<NodeId, i128> {
        let mut distance = std::collections::BTreeMap::from([(source, 0i128)]);
        // First in, first out: with negative weights a stack can revisit a
        // node exponentially often; a queue relaxes in rounds.
        let mut work = std::collections::VecDeque::from([source]);
        let mut budget = EDGE_LIMIT;
        while let Some(node) = work.pop_front() {
            observe(node);
            let Some(edges) = self.out_edges.get(&node) else {
                continue;
            };
            let base = distance[&node];
            for (next, weight) in edges.iter() {
                if budget == 0 {
                    // Each distance found is a real path's length, so a
                    // partial walk still bounds every node it reached.
                    return distance;
                }
                budget -= 1;
                charge();
                let candidate = base + weight;
                if distance.get(next).is_none_or(|known| candidate < *known) {
                    distance.insert(*next, candidate);
                    work.push_back(*next);
                }
            }
        }
        distance
    }

    fn lookup_operand(&self, domain: Domain, term: V<'_>) -> Option<NodeId> {
        self.operand_affines
            .get(&(domain, operand_views::operand_key(domain, term)))
            .and_then(|(node, offset)| (*offset == 0).then_some(*node).flatten())
    }

    /// The node for `term`, created with its pending links when new.
    fn node_view(&mut self, domain: Domain, term: V<'_>) -> NodeId {
        if let Some(node) = self.lookup_operand(domain, term) {
            return node;
        }
        let node = self.next;
        self.next += 1;
        let key = operand_views::operand_key(domain, term);
        self.invalidate_operand(domain, term);
        self.operand_affines.insert((domain, key), (Some(node), 0));
        self.domains.insert(node, domain);
        // Intrinsic mask bounds belong to the node when it is introduced,
        // so excluding one endpoint can tighten the maintained interval.
        // Inspect only the selected term and its literal mask.
        if matches!(domain, Domain::Int32 | Domain::UInt32)
            && let Some((mask, _)) = word_mask_view(term)
            && (domain == Domain::UInt32 || mask <= i128::from(i32::MAX))
        {
            self.tighten(node, Some(0), Some(mask));
        }
        if let Some((value, source, destination, modulus)) = narrow_cast_view(domain, term) {
            // A cast's value is always in its destination's range.
            self.tighten(node, Some(destination.0), Some(destination.1));
            if let (Some(base), 0) = self.affine_view(Domain::Int32, value) {
                self.cast_links.insert(
                    node,
                    CastLink {
                        base,
                        source,
                        modulus,
                    },
                );
                let waiting = self.casts_of.get(&base).cloned().unwrap_or_default();
                self.casts_of.insert(base, waiting.with_value(node));
                self.resolve_casts(node);
            }
        }
        if let Some(base) = sign_flip_view(domain, term) {
            match self.affine_view(domain, base) {
                (None, value) => {
                    let value = flip_sign(domain, value);
                    self.tighten(node, Some(value), Some(value));
                }
                (Some(base), 0) => {
                    self.flips.insert(base, (base, node));
                    self.flips.insert(node, (base, node));
                    self.resolve_flip(node);
                }
                // An offset base keeps the term opaque.
                (Some(_), _) => {}
            }
        }
        if domain == Domain::UInt32 {
            match self.affine_view(Domain::Int32, term) {
                (None, value) => {
                    let value = value.rem_euclid(UNSIGNED32_MODULUS);
                    self.tighten(node, Some(value), Some(value));
                }
                (Some(signed), 0) => {
                    self.readings.insert(signed, (signed, node));
                    self.readings.insert(node, (signed, node));
                    self.resolve_reading(node);
                }
                // An offset signed reading keeps the word opaque.
                (Some(_), _) => {}
            }
        }
        if let Some((base_domain, base, offset, nonnegative)) = link_parts_view(domain, term) {
            let base = self.affine_view(base_domain, base);
            match base {
                (None, constant) => {
                    // A constant base: the value is known when it fits.
                    let (min, max) = domain.range();
                    let value = constant + offset;
                    if value >= min && value <= max && (!nonnegative || constant >= 0) {
                        self.tighten(node, Some(value), Some(value));
                    }
                }
                (Some(base_node), base_offset) => {
                    let waiting = self.pending.get(&base_node).cloned().unwrap_or_default();
                    self.pending.insert(
                        base_node,
                        waiting.with_inserted(
                            node,
                            PendingLink {
                                offset: offset + base_offset,
                                domain,
                                nonnegative,
                            },
                        ),
                    );
                    if nonnegative {
                        self.conversions.insert(node, base_node);
                    }
                    self.resolve_pending(base_node);
                }
            }
        }
        node
    }

    /// `term` as a node and offset. A link its base's interval already
    /// justifies names the base directly rather than a new node, so the
    /// values `x + 1`, `x + 2`, ... share `x`'s node instead of each
    /// hanging an edge pair off it that every bound on `x` must walk.
    fn affine_view(&mut self, domain: Domain, term: V<'_>) -> Affine {
        if let Some(value) = constant_view(domain, term) {
            return (None, value);
        }
        let key = operand_views::operand_key(domain, term);
        if let Some(known) = self.operand_affines.get(&(domain, key.clone())) {
            return *known;
        }
        let affine = self.affine_view_uncached(domain, term);
        // Once a link is justified, later graph additions only tighten
        // its domain. Retain its coordinate, not the bounds used to find
        // it, so every growing prefix is admitted once per branch.
        self.invalidate_operand(domain, term);
        self.operand_affines.insert((domain, key), affine);
        affine
    }

    fn affine_view_uncached(&mut self, domain: Domain, term: V<'_>) -> Affine {
        if let Some(value) = constant_view(domain, term) {
            return (None, value);
        }
        if let Some(node) = self.lookup_operand(domain, term) {
            return (Some(node), 0);
        }
        if let Some((base_domain, base, offset, nonnegative)) = link_parts_view(domain, term) {
            let base = self.affine_view(base_domain, base);
            if base.0.is_some()
                && link_fits(self.affine_interval(base), offset, domain, nonnegative)
            {
                return (base.0, base.1 + offset);
            }
        }
        if let Some(base) = sign_flip_view(domain, term) {
            let base = self.affine_view(domain, base);
            if let Some(flipped) = self.known_flip(domain, base) {
                return flipped;
            }
        }
        if domain == Domain::UInt32 {
            let signed = self.affine_view(Domain::Int32, term);
            if let Some(unsigned) = self.known_reading(signed) {
                return unsigned;
            }
        }
        (Some(self.node_view(domain, term)), 0)
    }

    fn assume_overflow(&mut self, overflow: GraphOverflow<'_>, value: bool) {
        if !value {
            let operands = overflow
                .operands
                .map(|term| self.modular_affine(overflow.domain, term));
            charge();
            self.no_overflow = self.no_overflow.with_value(overflow.key(operands));
        }
    }

    /// `term`'s bitvector value as a node plus a constant modulo the
    /// domain's width: `1 + l` and `1 + v` share a key when `l` and `v`
    /// share a node, whether or not the sum wraps. Only the absence of
    /// overflow is keyed this way, which depends on the operands' bitvector
    /// values alone.
    fn modular_affine(&mut self, domain: Domain, mut term: V<'_>) -> Affine {
        let mut offset = 0;
        while let Some((base, part)) = operand_views::modular_parts_view(domain, term) {
            offset = wrap(domain, offset + part);
            term = base;
        }
        let (node, base_offset) = self.affine_view(domain, term);
        (node, wrap(domain, base_offset + offset))
    }

    /// `x ^ MIN` for `x` at `base`, when `x`'s sign is known.
    fn known_flip(&self, domain: Domain, base: Affine) -> Option<Affine> {
        Self::flip_reading(domain, base, |base| self.affine_interval(base))
    }

    fn flip_reading(
        domain: Domain,
        base: Affine,
        interval: impl FnOnce(Affine) -> (i128, i128),
    ) -> Option<Affine> {
        let min = domain.range().0;
        match base {
            (None, value) => Some((None, flip_sign(domain, value))),
            (Some(_), _) => {
                let (low, high) = interval(base);
                if low >= 0 {
                    Some((base.0, base.1 + min))
                } else if high < 0 {
                    Some((base.0, base.1 - min))
                } else {
                    None
                }
            }
        }
    }

    /// The `UInt32` reading of a 32-bit word whose `Int32` reading is
    /// `signed`, when its sign is known: the same value when it is
    /// non-negative, `2^32` more when it is negative.
    fn known_reading(&self, signed: Affine) -> Option<Affine> {
        Self::unsigned_reading(signed, |signed| self.affine_interval(signed))
    }

    fn unsigned_reading(
        signed: Affine,
        interval: impl FnOnce(Affine) -> (i128, i128),
    ) -> Option<Affine> {
        match signed {
            (None, value) => Some((None, value.rem_euclid(UNSIGNED32_MODULUS))),
            (Some(_), _) => {
                let (low, high) = interval(signed);
                if low >= 0 {
                    Some(signed)
                } else if high < 0 {
                    Some((signed.0, signed.1 + UNSIGNED32_MODULUS))
                } else {
                    None
                }
            }
        }
    }

    /// A stated edge is a keyed lookup even when its source has more
    /// neighbours than the bounded path search may visit.
    fn direct_difference_bound(&self, from: Affine, to: Affine) -> Option<i128> {
        charge();
        let (Some(from_node), Some(to_node)) = (from.0, to.0) else {
            return None;
        };
        let weight = if from_node == to_node {
            0
        } else {
            *self.out_edges.get(&from_node)?.get(&to_node)?
        };
        Some(weight + to.1 - from.1)
    }

    /// The least known upper bound on `to - from`, from intervals and from
    /// the shortest path inside `from`'s component.
    fn difference_bound(&self, from: Affine, to: Affine) -> i128 {
        let (_, to_high) = self.affine_interval(to);
        let (from_low, _) = self.affine_interval(from);
        let by_intervals = to_high - from_low;
        let by_path = match (from.0, to.0) {
            (Some(from_node), Some(to_node)) => self
                .shortest_from(from_node)
                .get(&to_node)
                .map(|distance| distance + to.1 - from.1),
            _ => None,
        };
        by_path.map_or(by_intervals, |path| path.min(by_intervals))
    }

    pub(in crate::kernel) fn decide_stored(
        &self,
        field: &crate::kernel::StoredConditionTerm,
    ) -> Option<bool> {
        let view = field.producer_view();
        if let Some((format, relation, operands)) = view.comparison() {
            return self.decide_comparison_operands(format, relation, operands);
        }
        if let Some([a, b]) = view.written_address_operands() {
            return self.decide_address_equality(a, b);
        }
        if let Some([a, b]) = view.written_offset_operands() {
            return self.decide_offset_equality(a, b);
        }
        if view.pointer_values().is_some() {
            return None;
        }
        if let Some((format, operation, operands)) = field.producer_view().overflow() {
            return self.decide_overflow_operands(format, operation, operands);
        }
        if let Some(view) = native_comparison_view(view, true) {
            let view = view.widened().unwrap_or(view);
            if !matches!(
                view.format,
                MachineIntegerType::Int32
                    | MachineIntegerType::UInt32
                    | MachineIntegerType::Int64
                    | MachineIntegerType::UInt64
            ) {
                return None;
            }
            return match view.relation {
                Relation::Equal | Relation::NotEqual => self
                    .decide_equality_views(
                        view.format,
                        view.operands[0].operand_view(),
                        view.operands[1].operand_view(),
                    )
                    .map(|equal| equal == (view.relation == Relation::Equal)),
                _ => self.decide_shared_order(&view),
            };
        }
        field
            .producer_view()
            .constant()
            .or_else(|| self.decide(field.is_pointer_equality().then_some(field)?))
    }

    pub(in crate::kernel) fn decide_address_equality(
        &self,
        a: &Address,
        b: &Address,
    ) -> Option<bool> {
        self.pointers.decide(a, b)
    }

    pub(in crate::kernel) fn decide_offset_equality<'a>(
        &self,
        mut a: &'a AddressOffset,
        mut b: &'a AddressOffset,
    ) -> Option<bool> {
        loop {
            if let Some(value) =
                offset_mismatch(a, b).or_else(|| self.pointers.decide_offsets(a, b))
            {
                return Some(value);
            }
            let Some((base_a, base_b)) = same_field_bases(a, b) else {
                break;
            };
            (a, b) = (base_a, base_b);
        }
        self.decide_stored(&scaled_offset_equality(a, b)?)
    }

    pub(in crate::kernel) fn decide_overflow_operands(
        &self,
        format: MachineIntegerType,
        operation: OverflowOperation,
        operands: [V<'_>; 2],
    ) -> Option<bool> {
        self.decide_graph_overflow(GraphOverflow::new(format, operation, operands)?)
    }

    /// What the inserted facts decide about a written condition.
    pub(crate) fn decide(&self, condition: &StoredConditionTerm) -> Option<bool> {
        let view = condition.operand_view();
        if let Some([a, b]) = view.written_address_operands() {
            return self.decide_address_equality(a, b);
        }
        let [a, b] = view.written_offset_operands()?;
        self.decide_offset_equality(a, b)
    }

    pub(in crate::kernel) fn decide_comparison_operands(
        &self,
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [V<'_>; 2],
    ) -> Option<bool> {
        if format.bits() < 32 {
            let condition =
                crate::kernel::StoredConditionTerm::written_machine_comparison_with_raw_reads(
                    format, relation, operands,
                );
            let widened = crate::kernel::machine_integer::comparison::narrow_comparison_as_int32(
                condition.producer_view(),
            )?;
            return self.decide_stored(&widened);
        }
        let domain = order_domain(format)?;
        if relation == CompareRelation::Equal {
            return self.decide_equality_views(format, operands[0], operands[1]);
        }
        let (relation, operands) = directed_machine_comparison(relation, operands, true);
        self.decide_order_operands(domain, operands, relation == Relation::Less)
    }
}

/// A fact context's graph: extended as the context assumes condition
/// facts, cleared when the context is rebuilt, and rebuilt from the context's
/// facts by the next query that finds it cleared. Clones share it, as proof branches share the context.
#[derive(Clone)]
pub(crate) struct ContextDifferenceGraph(std::sync::Arc<std::sync::OnceLock<DifferenceGraph>>);

impl Default for ContextDifferenceGraph {
    fn default() -> Self {
        Self(std::sync::Arc::new(std::sync::OnceLock::from(
            DifferenceGraph::new(),
        )))
    }
}

impl std::fmt::Debug for ContextDifferenceGraph {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("ContextDifferenceGraph")
    }
}

impl ContextDifferenceGraph {
    /// Follows the context assuming `condition` with `value`; a cleared
    /// graph stays cleared until its rebuild.
    pub(crate) fn assume(&mut self, condition: &crate::kernel::StoredConditionTerm, value: bool) {
        if let Some(graph) = self.0.get() {
            let view = condition.producer_view();
            let eligible = if let Some((format, operation, operands)) = view.overflow() {
                GraphOverflow::new(format, operation, operands).is_some()
            } else if let Some((format, _, _)) = view.comparison() {
                order_domain(format).is_some() || format.bits() < 32
            } else if let Some(view) = native_comparison_view(view, value) {
                order_domain(view.format).is_some() || view.format.bits() < 32
            } else {
                !view.is_integer_comparison()
                    && condition
                        .is_pointer_equality()
                        .then_some(condition)
                        .is_some_and(expresses)
            };
            if eligible {
                let mut graph = graph.clone();
                graph.assume_stored_condition(condition, value);
                self.0 = std::sync::Arc::new(std::sync::OnceLock::from(graph));
            }
        }
    }

    /// Restarts from no facts, for a context about to re-assume all of its
    /// facts.
    pub(crate) fn reset(&mut self) {
        *self = Self::default();
    }

    /// The graph, unless it was cleared and not yet rebuilt.
    pub(crate) fn built(&self) -> Option<&DifferenceGraph> {
        self.0.get()
    }

    /// The graph of the context's `facts`, rebuilt from them when cleared.
    pub(crate) fn graph<'a>(
        &self,
        facts: impl FnOnce() -> Vec<(&'a crate::kernel::StoredConditionTerm, bool)>,
    ) -> &DifferenceGraph {
        self.0.get_or_init(|| {
            let mut graph = DifferenceGraph::new();
            for (condition, value) in facts() {
                graph.assume_stored_condition(condition, value);
            }
            graph
        })
    }
}

fn equality_domains(format: MachineIntegerType) -> &'static [Domain] {
    match format {
        MachineIntegerType::Int8 => &[Domain::Narrow(MachineIntegerType::Int8)],
        MachineIntegerType::UInt8 => &[Domain::Narrow(MachineIntegerType::UInt8)],
        MachineIntegerType::Int16 => &[Domain::Narrow(MachineIntegerType::Int16)],
        MachineIntegerType::UInt16 => &[Domain::Narrow(MachineIntegerType::UInt16)],
        MachineIntegerType::Int32 | MachineIntegerType::UInt32 => &[Domain::Int32],
        _ => &[Domain::Int64, Domain::UInt64],
    }
}

// Keep the existing native widening boundary for explicitly written inputs.
// Shared inputs add only the two cast roots, retaining the operand DAGs.
/// Whether difference logic reads anything from a fact about `condition`.
fn expresses(condition: &StoredConditionTerm) -> bool {
    matches!(
        condition.pointer_equality(),
        Some(
            crate::kernel::PointerEquality::Address(_) | crate::kernel::PointerEquality::Pointer(_)
        )
    ) || offset_equality(condition).is_some()
}

/// Signed overflow operations tracked by the difference graph.
#[derive(Clone, Copy)]
struct GraphOverflow<'a> {
    domain: Domain,
    operation: OverflowOperation,
    operands: [V<'a>; 2],
}

impl<'a> GraphOverflow<'a> {
    fn new(
        format: MachineIntegerType,
        operation: OverflowOperation,
        operands: [V<'a>; 2],
    ) -> Option<Self> {
        let domain = match format {
            MachineIntegerType::Int32 => Domain::Int32,
            MachineIntegerType::Int64 if operation != OverflowOperation::ShiftLeft => Domain::Int64,
            _ => return None,
        };
        Some(Self {
            domain,
            operation,
            operands,
        })
    }

    fn key(self, [mut a, mut b]: [Affine; 2]) -> OverflowKey {
        if matches!(
            self.operation,
            OverflowOperation::Add | OverflowOperation::Multiply
        ) && b < a
        {
            std::mem::swap(&mut a, &mut b);
        }
        (self.domain, self.operation, a, b)
    }
}

type OverflowKey = (Domain, OverflowOperation, Affine, Affine);

/// Whether a value in `(low, high)` plus `offset` stays in `domain` (and,
/// for a conversion that keeps only non-negative values, is non-negative).
/// The converted value is the sum: `(uint64)(x - 5)` waits on `x`, and
/// `x >= 0` does not make `x - 5` non-negative.
fn link_fits((low, high): (i128, i128), offset: i128, domain: Domain, nonnegative: bool) -> bool {
    let (min, max) = domain.range();
    let min = if nonnegative { min.max(0) } else { min };
    low + offset >= min && high + offset <= max
}

/// Whether a converted word at most `converted_high` has a non-negative
/// operand, for the waiting conversion `link` of an operand at least
/// `base_low + link.offset`. A negative operand `v` converts to `v + 2^64`,
/// or to `v + 2^32` when a `uint32` is read as `int64`, so a word below that
/// sum for the least `v` converts a non-negative one.
fn conversion_keeps_sign(base_low: i128, link: PendingLink, converted_high: i128) -> bool {
    let modulus = match link.domain {
        Domain::UInt64 => 1i128 << 64,
        // `Int64FromUInt32`, the only signed conversion that waits for a sign.
        Domain::Int64 => UNSIGNED32_MODULUS,
        _ => return false,
    };
    link.nonnegative && converted_high < base_low + link.offset + modulus
}

/// A cast between integer types held as `int32` values: its operand, the
/// source type's range, and the modulus of the destination's width.
#[derive(Clone, Copy, Debug)]
struct CastLink {
    base: NodeId,
    source: (i128, i128),
    modulus: i128,
}

/// The range of a narrow integer type as its `int32` value holds it.
fn narrow_range(kind: crate::kernel::MachineIntegerType) -> Option<(i128, i128)> {
    use crate::kernel::MachineIntegerType as M;
    Some(match kind {
        M::Int8 => (-128, 127),
        M::UInt8 => (0, 255),
        M::Int16 => (-32_768, 32_767),
        M::UInt16 => (0, 65_535),
        M::Int32 => (i128::from(i32::MIN), i128::from(i32::MAX)),
        _ => return None,
    })
}

/// The interval `[low, high]` of mathematical values taken modulo `domain`'s
/// width: shifted by the multiple of the modulus that lands its low end in
/// `domain`, or all of `domain` when it then does not fit.
fn wrap_interval(domain: Domain, low: i128, high: i128) -> (i128, i128) {
    wrap_range(domain.range(), low, high)
}

/// `wrap_interval` into the range `[min, max]`.
fn wrap_range((min, max): (i128, i128), low: i128, high: i128) -> (i128, i128) {
    let modulus = max - min + 1;
    let shift = (low - min).div_euclid(modulus) * modulus;
    let (low, high) = (low - shift, high - shift);
    if high <= max { (low, high) } else { (min, max) }
}

/// `value ^ MIN` in a signed `domain`.
fn flip_sign(domain: Domain, value: i128) -> i128 {
    let min = domain.range().0;
    if value >= 0 { value + min } else { value - min }
}

/// A pointer offset as `value * width` for an `int32` value, or a constant
/// byte offset. Exact: the product is formed in 64 bits.
enum ScaledOffset {
    Scaled(crate::kernel::SharedMachineIntegerTerm, i64),
    Bytes(i64),
}

fn scaled_offset(offset: &crate::kernel::AddressOffset) -> Option<ScaledOffset> {
    match offset.view() {
        OffsetView::Int32Scaled { index, byte_width } if byte_width != 0 => {
            Some(ScaledOffset::Scaled(index, byte_width))
        }
        OffsetView::Constant(bytes) => Some(ScaledOffset::Bytes(bytes)),
        _ => None,
    }
}

/// `a == b` for two pointer offsets as an index-domain equality: equal widths
/// compare their values, and a constant byte offset that is a whole
/// number of elements compares the value with that count.
fn offset_equality(condition: &StoredConditionTerm) -> Option<crate::kernel::StoredConditionTerm> {
    let [a, b] = condition.operand_view().written_offset_operands()?;
    scaled_offset_equality(a, b)
}

fn scaled_offset_equality<'a>(
    mut a: &'a AddressOffset,
    mut b: &'a AddressOffset,
) -> Option<crate::kernel::StoredConditionTerm> {
    while let Some((base_a, base_b)) = same_field_bases(a, b) {
        (a, b) = (base_a, base_b);
    }
    // Wide scaled offsets also denote exact products, so cancelling their
    // common nonzero stride preserves equality and disequality. Keep the
    // full index domain; no low-word projection is involved.
    let wide = match (a.view(), b.view()) {
        (
            OffsetView::Int64Scaled {
                index: a,
                byte_width: wa,
                unsigned: ua,
            },
            OffsetView::Int64Scaled {
                index: b,
                byte_width: wb,
                unsigned: ub,
            },
        ) if wa == wb && wa != 0 && ua == ub => Some((a, b)),
        (
            OffsetView::Int64Scaled {
                index: value,
                byte_width,
                unsigned,
            },
            OffsetView::Constant(bytes),
        )
        | (
            OffsetView::Constant(bytes),
            OffsetView::Int64Scaled {
                index: value,
                byte_width,
                unsigned,
            },
        ) if bytes.checked_rem(byte_width) == Some(0) => {
            let count = bytes.checked_div(byte_width)?;
            let count = if unsigned {
                crate::kernel::KernelTerm::machine_word(
                    MachineIntegerType::UInt64,
                    u128::from(u64::try_from(count).ok()?),
                )
            } else {
                crate::kernel::KernelTerm::machine_word(
                    MachineIntegerType::Int64,
                    u128::from(count as u64),
                )
            };
            Some((value, V::Shared(&count).retain(MachineIntegerType::Int64)))
        }
        _ => None,
    };
    if let Some((a, b)) = wide {
        // Equality compares all 64 bits. The native int64 equality accepted
        // either literal spelling; the shared observation needs the literal
        // expressed at its signed comparison format.
        let operands = [a.operand_view(), b.operand_view()];
        let literals = operands.map(|operand| {
            operand.uint64_constant().map(|bits| {
                crate::kernel::KernelTerm::machine_word(MachineIntegerType::Int64, u128::from(bits))
            })
        });
        return Some(
            crate::kernel::machine_integer::comparison::condition_for_operand_views(
                MachineIntegerType::Int64,
                CompareRelation::Equal,
                std::array::from_fn(|i| literals[i].as_ref().map(V::Shared).unwrap_or(operands[i])),
            ),
        );
    }
    let (a, b) = match (scaled_offset(a)?, scaled_offset(b)?) {
        (ScaledOffset::Scaled(a, wa), ScaledOffset::Scaled(b, wb)) if wa == wb => (
            a.operand_view().retain(MachineIntegerType::Int32),
            b.operand_view().retain(MachineIntegerType::Int32),
        ),
        (ScaledOffset::Scaled(value, width), ScaledOffset::Bytes(bytes))
        | (ScaledOffset::Bytes(bytes), ScaledOffset::Scaled(value, width))
            if bytes % width == 0 =>
        {
            let count = i32::try_from(bytes / width).ok()?;
            (
                value.operand_view().retain(MachineIntegerType::Int32),
                V::Shared(&crate::kernel::KernelTerm::int32_literal(count as u32))
                    .retain(MachineIntegerType::Int32),
            )
        }
        _ => return None,
    };
    Some(
        crate::kernel::machine_integer::comparison::condition_for_operand_views(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            [a.operand_view(), b.operand_view()],
        ),
    )
}

/// The bases of two offsets that add one constant field offset to each
/// (`p->size` and `q->size`): the offsets are equal exactly when the bases
/// are, since adding one constant is injective.
fn same_field_bases<'a>(
    a: &'a AddressOffset,
    b: &'a AddressOffset,
) -> Option<(&'a AddressOffset, &'a AddressOffset)> {
    match (a.view(), b.view()) {
        (OffsetView::Add(a_base, a_field), OffsetView::Add(b_base, b_field))
            if matches!(
                (a_field.view(), b_field.view()),
                (OffsetView::Constant(a_field), OffsetView::Constant(b_field)) if a_field == b_field
            ) =>
        {
            Some((a_base, b_base))
        }
        _ => None,
    }
}

/// Two pointer offsets that cannot be equal whatever their values: a
/// constant byte offset that no whole number of `int32` elements reaches.
fn offset_mismatch(
    a: &crate::kernel::AddressOffset,
    b: &crate::kernel::AddressOffset,
) -> Option<bool> {
    match (scaled_offset(a)?, scaled_offset(b)?) {
        (ScaledOffset::Scaled(_, width), ScaledOffset::Bytes(bytes))
        | (ScaledOffset::Bytes(bytes), ScaledOffset::Scaled(_, width)) => {
            let count = bytes / width;
            (bytes % width != 0 || i32::try_from(count).is_err()).then_some(false)
        }
        _ => None,
    }
}

/// Known low bits of 64-bit values: `term ≡ r (mod 2^k)`, from facts
/// `x & (2^k - 1) == c` and from 64-bit equalities, which define one side's
/// residue through the other's. Residues survive wrapping, so they relate
/// `addr + 1` to `addr` where a difference link (which needs no wrap) does
/// not: an 8-aligned `addr` gives `(addr + 1) & 3 == 1`.
#[derive(Clone, Debug, Default)]
struct Residues {
    known: PersistentMap<OperandKey, Residue>,
    /// Key edges by numeric identity, but follow the operand as it was
    /// stated. A numeric observation can hide an address inside a sum.
    equal_to: PersistentMap<OperandKey, PersistentMap<OperandKey, KernelTerm>>,
}

/// `value mod 2^bits`, with `bits == 64` the exact value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Residue {
    bits: u32,
    value: u64,
}

impl Residue {
    fn new(bits: u32, value: u64) -> Self {
        let bits = bits.min(64);
        Self {
            bits,
            value: value & low_mask(bits),
        }
    }

    fn exact(value: u64) -> Self {
        Self::new(64, value)
    }

    fn combine(self, other: Self, op: impl Fn(u64, u64) -> u64) -> Self {
        Self::new(self.bits.min(other.bits), op(self.value, other.value))
    }

    fn better(a: Option<Self>, b: Option<Self>) -> Option<Self> {
        match (a, b) {
            (Some(a), Some(b)) => Some(if b.bits > a.bits { b } else { a }),
            (a, b) => a.or(b),
        }
    }
}

fn low_mask(bits: u32) -> u64 {
    if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    }
}

impl Residues {
    /// How far a residue follows stated equalities and term structure.
    const DEPTH: u32 = 6;

    /// An operand's key: its address observation's, or its 64-bit key.
    fn admission_key(&mut self, term: V<'_>) -> OperandKey {
        self.query_key(term)
    }

    fn query_key(&self, term: V<'_>) -> OperandKey {
        OperandKey::for_format(MachineIntegerType::Int64, term)
    }

    fn constant(term: V<'_>) -> Option<u64> {
        term.int64_constant()
            .map(|value| value as u64)
            .or_else(|| term.uint64_constant())
    }

    fn assume_equal_views(&mut self, a: V<'_>, b: V<'_>) {
        charge();
        for (side, other) in [(a, b), (b, a)] {
            if let Some((
                MachineIntegerType::Int64 | MachineIntegerType::UInt64,
                MachineBinaryOp::BitwiseAnd,
                [x, mask],
            )) = side.binary()
                && let (Some(mask), Some(c)) = (Self::constant(mask), Self::constant(other))
                && mask != 0
                && mask & mask.wrapping_add(1) == 0
                && c & !mask == 0
            {
                let key = self.admission_key(x);
                self.known
                    .insert(key, Residue::new(64 - mask.leading_zeros(), c));
            }
            if Self::constant(side).is_none() {
                let key = self.admission_key(side);
                let mut edges = self.equal_to.get(&key).cloned().unwrap_or_default();
                if edges.len() < EDGE_LIMIT {
                    let target = self.admission_key(other);
                    if edges.get(&target).is_none() {
                        let producer = match other {
                            V::Shared(root) => root.clone(),
                        };
                        edges.insert(target, producer);
                        self.equal_to.insert(key, edges);
                    }
                }
            }
        }
    }

    fn decide_equal_views(&self, a: V<'_>, b: V<'_>) -> Option<bool> {
        let (a, b) = (self.residue(a, Self::DEPTH)?, self.residue(b, Self::DEPTH)?);
        let bits = a.bits.min(b.bits);
        if (a.value ^ b.value) & low_mask(bits) != 0 {
            return Some(false);
        }
        (a.bits == 64 && b.bits == 64).then_some(true)
    }

    fn residue(&self, term: V<'_>, depth: u32) -> Option<Residue> {
        charge();
        if let Some(value) = Self::constant(term) {
            return Some(Residue::exact(value));
        }
        let key = self.query_key(term);
        let mut best = self.known.get(&key).copied();
        if depth == 0 {
            return best;
        }
        if let Some(equal) = self.equal_to.get(&key) {
            for (_, producer) in equal.iter().take(EDGE_LIMIT) {
                best = Residue::better(best, self.residue(V::Shared(producer), depth - 1));
            }
        }
        let structural =
            if let Some((MachineIntegerType::Int64 | MachineIntegerType::UInt64, op, [a, b])) =
                term.binary()
            {
                match op {
                    MachineBinaryOp::Add => self
                        .residue(a, depth - 1)
                        .zip(self.residue(b, depth - 1))
                        .map(|(a, b)| a.combine(b, u64::wrapping_add)),
                    MachineBinaryOp::Subtract => self
                        .residue(a, depth - 1)
                        .zip(self.residue(b, depth - 1))
                        .map(|(a, b)| a.combine(b, u64::wrapping_sub)),
                    MachineBinaryOp::BitwiseAnd
                    | MachineBinaryOp::BitwiseOr
                    | MachineBinaryOp::BitwiseXor => {
                        let (operand, c) = match (Self::constant(a), Self::constant(b)) {
                            (_, Some(c)) => (a, c),
                            (Some(c), _) => (b, c),
                            _ => return best,
                        };
                        let x = self.residue(operand, depth - 1);
                        match op {
                            MachineBinaryOp::BitwiseAnd => {
                                let cleared = Residue::new(c.trailing_zeros(), 0);
                                let known = x.map(|x| {
                                    if c & !low_mask(x.bits) == 0 {
                                        Residue::exact(x.value & c)
                                    } else {
                                        Residue::new(x.bits, x.value & c)
                                    }
                                });
                                Residue::better(known, (cleared.bits > 0).then_some(cleared))
                            }
                            MachineBinaryOp::BitwiseOr => {
                                x.map(|x| Residue::new(x.bits, x.value | c))
                            }
                            _ => x.map(|x| Residue::new(x.bits, x.value ^ c)),
                        }
                    }
                    _ => None,
                }
            } else if let Some(pointer) = term.integer_address().and_then(|a| a.written().ok()) {
                self.address_residue(pointer, depth - 1)
            } else {
                None
            };
        Residue::better(best, structural)
    }

    /// `addr(p + o)` is `addr(p) + o`: the address of a pointer whose
    /// offset is a sum, read through the address of one summand's pointer.
    fn address_residue(&self, pointer: &Address, depth: u32) -> Option<Residue> {
        let OffsetView::Add(left, right) = pointer.offset.view() else {
            return None;
        };
        let mut best = None;
        for (base, offset) in [(left, right), (right, left)] {
            let base = crate::kernel::KernelTerm::numeric_address_term(
                MachineIntegerType::UInt64,
                &pointer.with_offset(base.clone()),
                crate::kernel::AddressObjectClass::NONE,
            );
            let found = self
                .residue(V::Shared(&base), depth)
                .zip(offset_residue(offset))
                .map(|(a, b)| a.combine(b, u64::wrapping_add));
            best = Residue::better(best, found);
        }
        best
    }
}

/// The residue of a pointer offset's byte count: exact for constants, and
/// `0 mod 2^tz(w)` for `w` times an unknown index.
fn offset_residue(offset: &AddressOffset) -> Option<Residue> {
    charge();
    match offset.view() {
        OffsetView::Constant(bytes) => Some(Residue::exact(bytes as u64)),
        OffsetView::Int32Scaled { index, byte_width } => {
            match index.operand_view().word32_constant() {
                Some(index) => Some(Residue::exact(
                    i64::from(index as i32).wrapping_mul(byte_width) as u64,
                )),
                None => (byte_width != 0).then(|| Residue::new(byte_width.trailing_zeros(), 0)),
            }
        }
        OffsetView::Int64Scaled { byte_width, .. } => {
            (byte_width != 0).then(|| Residue::new(byte_width.trailing_zeros(), 0))
        }
        OffsetView::Add(a, b) => offset_residue(a)
            .zip(offset_residue(b))
            .map(|(a, b)| a.combine(b, u64::wrapping_add)),
        _ => None,
    }
}

/// Equality and disequality between pointer terms, as a union-find with
/// union by size (so a find walks at most a logarithmic chain) and, per
/// class root, the pointers known unequal to the class. A union merges the
/// smaller class's disequalities into the larger's.
#[derive(Clone, Debug, Default)]
struct PointerClasses {
    ids: PersistentMap<Address, NodeId>,
    terms: PersistentMap<NodeId, Address>,
    /// The ids of the pointers with each offset, for an offset question.
    by_offset: PersistentMap<AddressOffset, crate::persistent::PersistentSet<NodeId>>,
    parent: PersistentMap<NodeId, NodeId>,
    size: PersistentMap<NodeId, usize>,
    unequal: PersistentMap<NodeId, crate::persistent::PersistentSet<NodeId>>,
    next: NodeId,
}

impl PointerClasses {
    fn id(&mut self, pointer: &Address) -> NodeId {
        if let Some(id) = self.ids.get(pointer) {
            return *id;
        }
        charge();
        let id = self.next;
        self.next += 1;
        self.ids.insert(pointer.clone(), id);
        self.terms.insert(id, pointer.clone());
        let mut same_offset = self
            .by_offset
            .get(&pointer.offset)
            .cloned()
            .unwrap_or_default();
        same_offset = same_offset.with_value(id);
        self.by_offset.insert(pointer.offset.clone(), same_offset);
        id
    }

    fn find(&self, mut id: NodeId) -> NodeId {
        while let Some(parent) = self.parent.get(&id) {
            charge();
            id = *parent;
        }
        id
    }

    /// Whether two class roots are known unequal, from the smaller of their
    /// disequality sets. Past `EDGE_LIMIT` entries it answers no, which
    /// only answers less.
    fn roots_unequal(&self, a: NodeId, b: NodeId) -> bool {
        let empty = crate::persistent::PersistentSet::default();
        let (a_set, b_set) = (
            self.unequal.get(&a).unwrap_or(&empty),
            self.unequal.get(&b).unwrap_or(&empty),
        );
        let (set, other) = if a_set.len() <= b_set.len() {
            (a_set, b)
        } else {
            (b_set, a)
        };
        set.iter().take(EDGE_LIMIT).any(|id| {
            charge();
            self.find(*id) == other
        })
    }

    /// Records `a == b` (`value`) or `a != b`; false when that contradicts
    /// what is recorded.
    fn assume(&mut self, a: &Address, b: &Address, value: bool) -> bool {
        let (a, b) = (self.id(a), self.id(b));
        let (root_a, root_b) = (self.find(a), self.find(b));
        if !value {
            if root_a == root_b {
                return false;
            }
            for (root, other) in [(root_a, b), (root_b, a)] {
                let set = self.unequal.get(&root).cloned().unwrap_or_default();
                self.unequal.insert(root, set.with_value(other));
            }
            return true;
        }
        if root_a == root_b {
            return true;
        }
        if self.roots_unequal(root_a, root_b) {
            return false;
        }
        let size = |root| self.size.get(&root).copied().unwrap_or(1);
        let (small, large) = if size(root_a) <= size(root_b) {
            (root_a, root_b)
        } else {
            (root_b, root_a)
        };
        let merged = size(small) + size(large);
        self.parent.insert(small, large);
        self.size.insert(large, merged);
        if let Some(moved) = self.unequal.get(&small).cloned() {
            let mut set = self.unequal.get(&large).cloned().unwrap_or_default();
            for id in moved.iter() {
                charge();
                set = set.with_value(*id);
            }
            self.unequal.insert(large, set);
            self.unequal.remove(&small);
        }
        true
    }

    fn decide(&self, a: &Address, b: &Address) -> Option<bool> {
        let (a, b) = (self.ids.get(a)?, self.ids.get(b)?);
        let (root_a, root_b) = (self.find(*a), self.find(*b));
        if root_a == root_b {
            Some(true)
        } else {
            self.roots_unequal(root_a, root_b).then_some(false)
        }
    }

    /// `a == b` for two offsets of one block, read from recorded pointers
    /// in a common block with those offsets: such pointers are equal
    /// exactly when their offsets are.
    fn decide_offsets(&self, a: &AddressOffset, b: &AddressOffset) -> Option<bool> {
        let (with_a, with_b) = (self.by_offset.get(a)?, self.by_offset.get(b)?);
        let pairs = with_a
            .iter()
            .flat_map(|left| with_b.iter().map(move |right| (left, right)));
        for (left, right) in pairs.take(EDGE_LIMIT) {
            charge();
            let (left, right) = (self.terms.get(left)?, self.terms.get(right)?);
            if left.base != right.base {
                continue;
            }
            if let Some(answer) = self.decide(left, right) {
                return Some(answer);
            }
        }
        None
    }
}

/// `value` reduced modulo `domain`'s width, into `[0, 2^width)`.
fn wrap(domain: Domain, value: i128) -> i128 {
    let (min, max) = domain.range();
    value.rem_euclid(max - min + 1)
}

#[cfg(test)]
#[path = "difference_graph/tests.rs"]
pub(crate) mod tests;
