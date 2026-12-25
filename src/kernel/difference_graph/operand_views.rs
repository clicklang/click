//! Borrowed arithmetic queries over the existing difference graph.
use super::*;
use std::collections::BTreeMap;
pub(super) mod cache;
use crate::kernel::assumptions::checked_scalar_facts::ScalarOperandKey as Key;

use crate::kernel::{MachineCastSpelling as E, MachineOperandView as V};
use cache::{Answer, Kind, QueryKey, Read};

pub(super) fn format(domain: Domain) -> MachineIntegerType {
    match domain {
        Domain::Int32 => MachineIntegerType::Int32,
        Domain::UInt32 => MachineIntegerType::UInt32,
        Domain::Int64 => MachineIntegerType::Int64,
        Domain::UInt64 => MachineIntegerType::UInt64,
        Domain::Narrow(ty) => ty,
    }
}

/// The key a graph operand is named by. A registered read's load variable
/// names that read, so it is keyed as the read it names.
pub(super) fn operand_key(domain: Domain, term: V<'_>) -> Key {
    let format = format(domain);
    if let Some(variable) = term.variable()
        && crate::kernel::is_load_variable(variable)
        && let Some(read) = crate::kernel::eval::registered_load_read_for_variable(variable)
    {
        let sibling = match format {
            MachineIntegerType::Int32 => Some(MachineIntegerType::UInt32),
            MachineIntegerType::UInt32 => Some(MachineIntegerType::Int32),
            MachineIntegerType::Int64 => Some(MachineIntegerType::UInt64),
            MachineIntegerType::UInt64 => Some(MachineIntegerType::Int64),
            _ => None,
        };
        if let Some(read_format) = std::iter::once(format)
            .chain(sibling)
            .find(|candidate| read.is_registered_at_format(*candidate))
        {
            let root = crate::kernel::KernelTerm::from_owned_machine_read(read_format, read)
                .with_machine_observation_type(format);
            return Key::for_format(format, V::Shared(&root));
        }
    }
    Key::for_format(format, term)
}

/// A literal's value in `domain`. A 32-bit literal is its word in either
/// 32-bit domain (K1); a nonnegative `int64` literal is also a `uint64` value.
pub(super) fn constant_view(domain: Domain, term: V<'_>) -> Option<i128> {
    use crate::kernel::MachineIntegerType as M;
    let (format, bits) = term.written_literal_bits()?;
    match domain {
        Domain::Int32 => term.written_word32().map(|word| i128::from(word as i32)),
        Domain::UInt32 => term.written_word32().map(i128::from),
        Domain::Int64 => (format == M::Int64).then_some(i128::from(bits as u64 as i64)),
        Domain::UInt64 => match format {
            M::UInt64 => Some(i128::from(bits as u64)),
            M::Int64 => Some(i128::from(bits as u64 as i64)).filter(|value| *value >= 0),
            _ => None,
        },
        Domain::Narrow(narrow)
            if format == narrow
                && matches!(
                    format,
                    M::Int8 | M::UInt8 | M::Int16 | M::UInt16 | M::Int128 | M::UInt128
                ) =>
        {
            crate::kernel::MachineIntegerConstant::from_term_bits(format, bits).to_i128()
        }
        Domain::Narrow(_) => None,
    }
}
fn binary_domain(domain: Domain, ty: MachineIntegerType) -> bool {
    match domain {
        Domain::Int32 => matches!(ty, MachineIntegerType::Int32 | MachineIntegerType::UInt32),
        Domain::Int64 => ty == MachineIntegerType::Int64,
        Domain::UInt64 => ty == MachineIntegerType::UInt64,
        _ => false,
    }
}
pub(super) fn modular_parts_view(domain: Domain, term: V<'_>) -> Option<(V<'_>, i128)> {
    let (ty, op, [a, b]) = term.binary()?;
    if !binary_domain(domain, ty) {
        return None;
    }
    match op {
        MachineBinaryOp::Add => constant_view(domain, b)
            .map(|k| (a, k))
            .or_else(|| constant_view(domain, a).map(|k| (b, k))),
        MachineBinaryOp::Subtract => constant_view(domain, b).map(|k| (a, -k)),
        _ => None,
    }
}
pub(super) fn link_parts_view(domain: Domain, term: V<'_>) -> Option<(Domain, V<'_>, i128, bool)> {
    if let Some((base, k)) = modular_parts_view(domain, term) {
        return Some((domain, base, k, false));
    }
    let (encoding, source, destination, base) = term.cast()?;
    match (domain, encoding) {
        (Domain::Int32 | Domain::UInt32, E::Generic)
            if crate::kernel::is_narrow_widening32(source, destination) =>
        {
            Some((Domain::Narrow(source), base, 0, false))
        }
        (Domain::Int32 | Domain::UInt32, E::Generic)
            if crate::kernel::is_sign_cast32(source, destination) =>
        {
            Some((domain, base, 0, false))
        }
        // C's `(ptrdiff_t)k` of a narrow `k`: every narrow value fits.
        (Domain::Int64, E::Generic)
            if destination == MachineIntegerType::Int64 && source.bits() < 32 =>
        {
            Some((Domain::Narrow(source), base, 0, false))
        }
        (Domain::Int64, E::Int64From32) => Some((Domain::Int32, base, 0, false)),
        (Domain::UInt64, E::UInt64From32) => Some((Domain::UInt32, base, 0, false)),
        (Domain::UInt64, E::UInt64FromInt64) => Some((Domain::Int64, base, 0, true)),
        (Domain::Int64, E::Int64FromUInt32) | (Domain::UInt64, E::UInt64FromInt32) => {
            Some((Domain::Int32, base, 0, true))
        }
        _ => None,
    }
}
pub(super) fn sign_flip_view(domain: Domain, term: V<'_>) -> Option<V<'_>> {
    let (ty, MachineBinaryOp::BitwiseXor, [a, b]) = term.binary()? else {
        return None;
    };
    if !matches!(domain, Domain::Int32 | Domain::Int64) || !binary_domain(domain, ty) {
        return None;
    }
    let min = domain.range().0;
    if constant_view(domain, b) == Some(min) {
        Some(a)
    } else if constant_view(domain, a) == Some(min) {
        Some(b)
    } else {
        None
    }
}

pub(super) fn narrow_cast_view(
    domain: Domain,
    term: V<'_>,
) -> Option<(V<'_>, (i128, i128), (i128, i128), i128)> {
    let (E::Generic, source, destination, value) = term.cast()? else {
        return None;
    };
    if domain != Domain::Int32 {
        return None;
    }
    let source = narrow_range(source)?;
    let destination = narrow_range(destination)?;
    Some((
        value,
        source,
        destination,
        destination.1 - destination.0 + 1,
    ))
}

pub(super) fn word_mask_view(term: V<'_>) -> Option<(i128, V<'_>)> {
    let (ty, MachineBinaryOp::BitwiseAnd, [a, b]) = term.binary()? else {
        return None;
    };
    if !binary_domain(Domain::Int32, ty) {
        return None;
    }
    constant_view(Domain::UInt32, b)
        .map(|mask| (mask, a))
        .or_else(|| constant_view(Domain::UInt32, a).map(|mask| (mask, b)))
}

struct Query<'a> {
    graph: &'a DifferenceGraph,
    frames: Vec<(Vec<Read>, bool)>,
    // Native guard dependencies prevent reuse across graph changes, but
    // this query borrows one immutable graph throughout its DAG walk.
    local_answers: BTreeMap<QueryKey, Answer>,
}

impl DifferenceGraph {
    pub(super) fn invalidate_operand(&mut self, domain: Domain, term: V<'_>) {
        self.shared_queries
            .invalidate(Read::Operand(domain, operand_key(domain, term)));
    }

    /// The existing order decision, with retained comparison operands.
    /// Word equality has the same truth in either signedness reading. Keep
    /// the native rule's exclusions, difference bounds and singleton ranges,
    /// but resolve selected shared operands without exporting their trees.
    pub(crate) fn decide_word_equality_views(&self, a: V<'_>, b: V<'_>) -> Option<bool> {
        self.decide_equality_views(MachineIntegerType::Int32, a, b)
    }

    pub(super) fn decide_equality_views(
        &self,
        format: MachineIntegerType,
        a: V<'_>,
        b: V<'_>,
    ) -> Option<bool> {
        if self.contradictory {
            return None;
        }
        let mut query = Query::new(self);
        let domains = if format.bits() == 32 {
            [Domain::Int32, Domain::UInt32]
        } else {
            [Domain::Int64, Domain::UInt64]
        };
        for domain in domains {
            if let (Some(a), Some(b)) = (query.resolve(domain, a), query.resolve(domain, b)) {
                match (a, b) {
                    ((Some(node), offset), (None, value))
                    | ((None, value), (Some(node), offset))
                        if self.excludes(node, value - offset) =>
                    {
                        return Some(false);
                    }
                    _ => {}
                }
                let ab = self.difference_bound(a, b);
                let ba = self.difference_bound(b, a);
                if ab <= 0 && ba <= 0 {
                    return Some(true);
                }
                if ab < 0 || ba < 0 {
                    return Some(false);
                }
            }
            let (a_low, a_high) = query.interval(domain, a);
            let (b_low, b_high) = query.interval(domain, b);
            if a_low == a_high && (a_low, a_high) == (b_low, b_high) {
                return Some(true);
            }
            if a_high < b_low || b_high < a_low {
                return Some(false);
            }
        }
        if format.bits() == 64 {
            self.residues.decide_equal_views(a, b)
        } else {
            None
        }
    }

    /// Rounding down by a nonzero divisor preserves a non-strict upper bound.
    /// Follow only the supplied dividend chain. The operands remain borrowed
    /// views, and divisor queries use the graph's existing selected indexes.
    pub(super) fn decide_rounded_upper_bound(
        &self,
        lower: V<'_>,
        upper: V<'_>,
        strict: bool,
    ) -> Option<bool> {
        if strict {
            return None;
        }
        let (MachineIntegerType::UInt64, MachineBinaryOp::Subtract, [dividend, removed]) =
            lower.binary()?
        else {
            return None;
        };
        let key = |value| Key::for_format(MachineIntegerType::UInt64, value);
        if key(dividend) == key(upper) {
            return None; // The direct dividend bound is handled by the caller.
        }
        let (MachineIntegerType::UInt64, MachineBinaryOp::Remainder, [same_dividend, divisor]) =
            removed.binary()?
        else {
            return None;
        };
        if key(same_dividend) != key(dividend) || !Query::new(self).nonzero(Domain::UInt64, divisor)
        {
            return None;
        }
        let premise = crate::kernel::machine_integer::comparison::condition_for_operand_views(
            MachineIntegerType::UInt64,
            crate::kernel::CompareRelation::LessEqual,
            [dividend, upper],
        );
        (self.decide_stored(&premise) == Some(true)).then_some(true)
    }

    pub(crate) fn decide_shared_order(
        &self,
        view: &crate::kernel::machine_integer::comparison::NativeComparisonView,
    ) -> Option<bool> {
        use crate::kernel::machine_integer::Relation;
        if self.contradictory {
            return None;
        }
        if let Some(widened) = view.widened() {
            return self.decide_shared_order(&widened);
        }
        let strict = match view.relation {
            Relation::Less => true,
            Relation::LessEqual => false,
            _ => return None,
        };
        self.decide_order_operands(
            order_domain(view.format)?,
            view.operands
                .each_ref()
                .map(|operand| operand.operand_view()),
            strict,
        )
    }

    pub(super) fn decide_order_operands(
        &self,
        domain: Domain,
        operands: [V<'_>; 2],
        strict: bool,
    ) -> Option<bool> {
        if self.contradictory {
            return None;
        }
        // Signedness casts of a 32-bit word preserve the bits read in this domain.
        let [lower, upper] = if matches!(domain, Domain::Int32 | Domain::UInt32) {
            operands.map(|operand| match operand.cast() {
                Some((E::Generic, source, destination, word))
                    if crate::kernel::is_sign_cast32(source, destination) =>
                {
                    word
                }
                _ => operand,
            })
        } else {
            operands
        };
        let mut query = Query::new(self);
        if domain == Domain::UInt64
            && let Some((MachineIntegerType::UInt64, op, [a, b])) = lower.binary()
            && operand_key(domain, a) == operand_key(domain, upper)
        {
            // `a - a % k` by a nonzero `k`: the remainder is at most `a`.
            if op == MachineBinaryOp::Subtract
                && !strict
                && let Some((MachineIntegerType::UInt64, MachineBinaryOp::Remainder, [x, k])) =
                    b.binary()
                && operand_key(domain, x) == operand_key(domain, a)
                && query.nonzero(domain, k)
            {
                return Some(true);
            }
            if op == MachineBinaryOp::Subtract
                && let (Some(a), Some(b)) = (query.resolve(domain, a), query.resolve(domain, b))
                && self.difference_bound(a, b) <= 0
                && (!strict || self.affine_interval(b).0 >= 1)
            {
                return Some(true);
            }
            // `a % 0` is an opaque value: only a nonzero divisor bounds it.
            if op == MachineBinaryOp::Remainder && !strict && query.nonzero(domain, b) {
                return Some(true);
            }
        }
        if domain == Domain::UInt64
            && let Some(value) = self.decide_rounded_upper_bound(lower, upper, strict)
        {
            return Some(value);
        }
        let (holds, fails) = match (query.resolve(domain, lower), query.resolve(domain, upper)) {
            (Some(lower), Some(upper)) => {
                if lower.0.is_some() && upper.0.is_some() {
                    if self
                        .direct_difference_bound(upper, lower)
                        .is_some_and(|bound| bound <= -i128::from(strict))
                    {
                        return Some(true);
                    }
                    if self
                        .direct_difference_bound(lower, upper)
                        .is_some_and(|bound| bound <= -i128::from(!strict))
                    {
                        return Some(false);
                    }
                }
                (
                    self.difference_bound(upper, lower),
                    self.difference_bound(lower, upper),
                )
            }
            _ => {
                let (l0, l1) = query.interval(domain, lower);
                let (u0, u1) = query.interval(domain, upper);
                (l1 - u0, u1 - l0)
            }
        };
        if holds <= -i128::from(strict) {
            Some(true)
        } else if fails <= -i128::from(!strict) {
            Some(false)
        } else {
            None
        }
    }

    /// The interval of a sum of indexes times their strides, in exact
    /// integers. `None` when a product may not fit `int64`, where the offset
    /// it spells is a wrapped one. `i - j` at one stride also reads the
    /// recorded difference of the two.
    pub(in crate::kernel) fn scaled_index_sum(
        &self,
        indexes: &[crate::kernel::reasoning::path_facts::ScaledElementOffset],
    ) -> Option<(i128, i128)> {
        use MachineBinaryOp as Op;
        if self.contradictory {
            return None;
        }
        fn int64(term: V<'_>, operation: Op) -> Option<[V<'_>; 2]> {
            let (ty, op, operands) = term.binary()?;
            (ty == MachineIntegerType::Int64 && op == operation).then_some(operands)
        }
        let mut query = Query::new(self);
        let mut sum = (0, 0);
        let mut terms = Vec::with_capacity(indexes.len());
        for element in indexes {
            let domain = if element.signed {
                Domain::Int64
            } else {
                Domain::UInt64
            };
            let mut index = element.index.operand_view();
            let mut stride = i128::from(element.stride);
            // `a - j` displaces by `(0 - j) * w` or by `0 - j * w`.
            let mut negated = false;
            if let Some([zero, subtracted]) = int64(index, Op::Subtract)
                && constant_view(domain, zero) == Some(0)
            {
                (index, negated) = (subtracted, true);
                if stride == 1
                    && let Some([factor, width]) = int64(index, Op::Multiply)
                    && let Some(width) = constant_view(domain, width).filter(|width| *width > 0)
                {
                    (index, stride) = (factor, width);
                }
            }
            let (low, high) = query.interval(domain, index);
            let (low, high) = (low * stride, high * stride);
            if low < -i128::from(i64::MAX) || high > i128::from(i64::MAX) {
                return None;
            }
            let (low, high) = if negated { (-high, -low) } else { (low, high) };
            sum = (sum.0 + low, sum.1 + high);
            terms.push((domain, stride, index, negated));
        }
        if let [(domain, stride, i, false), (other, width, j, true)]
        | [(other, width, j, true), (domain, stride, i, false)] = terms[..]
            && (domain, stride) == (other, width)
        {
            let (low, high) = query.difference(domain, i, j);
            sum = (sum.0.max(low * stride), sum.1.min(high * stride));
        }
        Some(sum)
    }

    pub(crate) fn decide_overflow_query(
        &self,
        query: &crate::kernel::machine_integer::definedness::OverflowQueryView,
    ) -> Option<bool> {
        let operands = query
            .operands
            .each_ref()
            .map(|operand| operand.operand_view());
        self.decide_graph_overflow(GraphOverflow::new(
            query.format,
            query.operation_kind(),
            operands,
        )?)
    }

    pub(super) fn decide_graph_overflow(&self, overflow: GraphOverflow<'_>) -> Option<bool> {
        use OverflowOperation as Op;
        let GraphOverflow {
            domain,
            operation,
            operands: [a, b],
        } = overflow;
        if self.contradictory {
            // Dead paths only discharge arithmetic and division overflow.
            return (operation != Op::ShiftLeft).then_some(false);
        }
        let mut read = Query::new(self);
        if let (Some(a), Some(b)) = (
            read.modular_resolve(domain, a),
            read.modular_resolve(domain, b),
        ) && self.no_overflow.contains(&overflow.key([a, b]))
        {
            return Some(false);
        }
        if operation == Op::ShiftLeft {
            let count = constant_view(domain, b)?;
            if !(0..32).contains(&count) {
                return None;
            }
            let (low, high) = read.interval(domain, a);
            return (low >= 0 && high <= i128::from(i32::MAX >> count)).then_some(false);
        }
        let (a0, a1) = read.interval(domain, a);
        let (b0, b1) = read.interval(domain, b);
        let (lo, hi) = match operation {
            Op::Add => (a0 + b0, a1 + b1),
            Op::Subtract => read.difference(domain, a, b),
            Op::Multiply => {
                let p = [a0 * b0, a0 * b1, a1 * b0, a1 * b1];
                (*p.iter().min()?, *p.iter().max()?)
            }
            Op::Divide => {
                let divisor = read.resolve(domain, b);
                let excludes = |value| {
                    matches!(divisor, Some((Some(node), offset))
                    if self.excludes(node, value - offset))
                };
                let no_pair = a0 > domain.range().0 || b0 > -1 || b1 < -1 || excludes(-1);
                // Only the 64-bit division condition includes a zero divisor.
                return (no_pair && (domain == Domain::Int32 || b0 > 0 || b1 < 0 || excludes(0)))
                    .then_some(false);
            }
            Op::ShiftLeft => unreachable!("shift handled above"),
        };
        let (min, max) = domain.range();
        (lo >= min && hi <= max).then_some(false)
    }
}
impl<'a> Query<'a> {
    fn new(graph: &'a DifferenceGraph) -> Self {
        Self {
            graph,
            frames: Vec::new(),
            local_answers: BTreeMap::new(),
        }
    }
    fn depend(&mut self, input: Read) {
        if let Some((reads, _)) = self.frames.last_mut() {
            reads.push(input);
        }
    }
    fn uncacheable(&mut self) {
        if let Some((_, cacheable)) = self.frames.last_mut() {
            *cacheable = false;
        }
    }
    fn begin(&mut self, key: QueryKey) -> Option<Answer> {
        if let Some(answer) = self.local_answers.get(&key).copied() {
            self.uncacheable();
            return Some(answer);
        }
        self.depend(Read::Query(key));
        // A native conditional can re-enter graph decisions while resolving
        // an operand. Hold the cache lock only for lookup or insertion, never
        // across that recursive work.
        let hit = self.graph.shared_queries.lock().get(&key);
        if hit.is_none() {
            self.frames.push((Vec::new(), true));
        }
        hit
    }
    fn finish(&mut self, key: QueryKey, root: &crate::kernel::KernelTerm, answer: Answer) {
        let (reads, cacheable) = self.frames.pop().expect("range query frame");
        if cacheable {
            self.graph
                .shared_queries
                .lock()
                .insert(key, root, answer, reads);
        } else {
            self.local_answers.insert(key, answer);
            self.uncacheable();
        }
    }
    fn affine_interval(&mut self, (node, offset): Affine) -> (i128, i128) {
        let Some(node) = node else {
            return (offset, offset);
        };
        self.depend(Read::Truncation);
        let graph = self.graph;
        let (low, high) = graph.read_interval_observed(node, |node| self.depend(Read::Node(node)));
        (low + offset, high + offset)
    }
    fn difference_bound(&mut self, from: Affine, to: Affine) -> i128 {
        let by_intervals = self.affine_interval(to).1 - self.affine_interval(from).0;
        let graph = self.graph;
        let by_path = match (from.0, to.0) {
            (Some(from_node), Some(to_node)) => graph
                .shortest_from_observed(from_node, |node| self.depend(Read::Node(node)))
                .get(&to_node)
                .map(|distance| distance + to.1 - from.1),
            _ => None,
        };
        by_path.map_or(by_intervals, |path| path.min(by_intervals))
    }
    fn known_reading(&mut self, signed: Affine) -> Option<Affine> {
        DifferenceGraph::unsigned_reading(signed, |base| self.affine_interval(base))
    }
    fn known_flip(&mut self, domain: Domain, base: Affine) -> Option<Affine> {
        DifferenceGraph::flip_reading(domain, base, |base| self.affine_interval(base))
    }
    /// Whether the facts bound `term` above zero. A remainder by a divisor
    /// that may be zero is an opaque value and bounds nothing.
    fn nonzero(&mut self, domain: Domain, term: V<'_>) -> bool {
        if self.interval(domain, term).0 >= 1 {
            return true;
        }
        if let Some((Some(node), offset)) = self.resolve(domain, term) {
            self.depend(Read::Node(node));
            return self.graph.excludes(node, -offset);
        }
        false
    }

    fn resolve(&mut self, domain: Domain, term: V<'_>) -> Option<Affine> {
        let V::Shared(root) = term;
        let key = (Kind::Resolve, domain, root.id());
        if let Some(Answer::Resolve(hit)) = self.begin(key) {
            return hit;
        }
        let result = self.resolve_uncached(domain, term);
        self.finish(key, root, Answer::Resolve(result));
        result
    }
    fn resolve_uncached(&mut self, domain: Domain, term: V<'_>) -> Option<Affine> {
        if let Some(value) = constant_view(domain, term) {
            return Some((None, value));
        }
        let key = operand_key(domain, term);
        self.depend(Read::Operand(domain, key.clone()));
        if let Some(affine) = self.graph.operand_affines.get(&(domain, key)) {
            return Some(*affine);
        }
        if let Some(base) = sign_flip_view(domain, term) {
            let base = self.resolve(domain, base)?;
            return self.known_flip(domain, base);
        }
        if domain == Domain::UInt32 {
            let base = self.resolve(Domain::Int32, term)?;
            return self.known_reading(base);
        }
        let (base_domain, base, offset, nonnegative) = link_parts_view(domain, term)?;
        let base = self.resolve(base_domain, base)?;
        link_fits(self.affine_interval(base), offset, domain, nonnegative)
            .then_some((base.0, base.1 + offset))
    }
    fn modular_resolve(&mut self, domain: Domain, term: V<'_>) -> Option<Affine> {
        let modular = |query: &mut Self| {
            if let Some((base, k)) = modular_parts_view(domain, term) {
                query
                    .modular_resolve(domain, base)
                    .map(|(node, offset)| (node, wrap(domain, offset + k)))
            } else {
                query
                    .resolve(domain, term)
                    .map(|(node, offset)| (node, wrap(domain, offset)))
            }
        };
        let V::Shared(root) = term;
        let key = (Kind::ModularResolve, domain, root.id());
        if let Some(Answer::Resolve(hit)) = self.begin(key) {
            return hit;
        }
        let result = modular(self);
        self.finish(key, root, Answer::Resolve(result));
        result
    }
    fn interval(&mut self, domain: Domain, term: V<'_>) -> (i128, i128) {
        let V::Shared(root) = term;
        let key = (Kind::Interval, domain, root.id());
        if let Some(Answer::Interval(hit)) = self.begin(key) {
            return hit;
        }
        let result = self.interval_uncached(domain, term);
        self.finish(key, root, Answer::Interval(result));
        result
    }
    fn interval_uncached(&mut self, domain: Domain, term: V<'_>) -> (i128, i128) {
        let (n0, n1) = self
            .resolve(domain, term)
            .map_or_else(|| domain.range(), |a| self.affine_interval(a));
        let (s0, s1) = self.structural(domain, term);
        let other = match domain {
            Domain::Int64 => Some(Domain::UInt64),
            Domain::UInt64 => Some(Domain::Int64),
            _ => None,
        };
        let (o0, o1) = other.and_then(|d| self.resolve(d, term)).map_or_else(
            || domain.range(),
            |a| {
                let (lo, hi) = self.affine_interval(a);
                wrap_interval(domain, lo, hi)
            },
        );
        (n0.max(s0).max(o0), n1.min(s1).min(o1))
    }
    fn difference(&mut self, domain: Domain, a: V<'_>, b: V<'_>) -> (i128, i128) {
        if operand_key(domain, a) == operand_key(domain, b) {
            return (0, 0);
        }
        let (a0, a1) = self.interval(domain, a);
        let (b0, b1) = self.interval(domain, b);
        let (mut lo, mut hi) = (a0 - b1, a1 - b0);
        if let (Some(a), Some(b)) = (self.resolve(domain, a), self.resolve(domain, b)) {
            hi = hi.min(self.difference_bound(b, a));
            lo = lo.max(-self.difference_bound(a, b));
        }
        (lo, hi)
    }
    fn structural(&mut self, domain: Domain, term: V<'_>) -> (i128, i128) {
        use MachineBinaryOp as Op;
        use MachineIntegerType as M;
        if let Some((condition, [left, right])) = term.conditional_view() {
            self.uncacheable();
            // The difference graph decides atomic predicates. A Boolean connective
            // leaves both arms possible, just as it did in the written graph query.
            let decision = condition.constant().or_else(|| {
                if condition.is_bool_value_form() {
                    None
                } else {
                    self.graph.decide_stored(&condition.stored_field())
                }
            });
            return match decision {
                Some(true) => self.interval(domain, left),
                Some(false) => self.interval(domain, right),
                None => {
                    let (a, b) = self.interval(domain, left);
                    let (c, d) = self.interval(domain, right);
                    (a.min(c), b.max(d))
                }
            };
        }
        if domain == Domain::UInt32 {
            if let Some((ty, Op::BitwiseAnd, [a, b])) = term.binary()
                && matches!(ty, M::Int32 | M::UInt32)
                && let Some((mask, value)) = constant_view(domain, b)
                    .map(|k| (k, a))
                    .or_else(|| constant_view(domain, a).map(|k| (k, b)))
            {
                charge();
                let (lo, hi) = self.interval(domain, value);
                return if lo == hi {
                    (lo & mask, lo & mask)
                } else {
                    (0, hi.min(mask))
                };
            }
            charge();
            let (lo, hi) = self.interval(Domain::Int32, term);
            return wrap_interval(domain, lo, hi);
        }
        charge();
        let result = if let Some((encoding, source, destination, value)) = term.cast() {
            match (domain, encoding) {
                // `(short)i` keeps the low bits of `i`.
                (Domain::Narrow(narrow), E::Generic)
                    if narrow == destination && source.bits() <= 64 =>
                {
                    let source = match source {
                        M::Int64 => Domain::Int64,
                        M::UInt64 => Domain::UInt64,
                        M::Int32 | M::UInt32 => Domain::Int32,
                        narrow => Domain::Narrow(narrow),
                    };
                    let (lo, hi) = self.interval(source, value);
                    wrap_interval(domain, lo, hi)
                }
                (Domain::Int32, E::Generic)
                    if crate::kernel::is_narrow_widening32(source, destination) =>
                {
                    self.interval(Domain::Narrow(source), value)
                }
                (Domain::Int64, E::Generic) if destination == M::Int64 && source.bits() < 32 => {
                    self.interval(Domain::Narrow(source), value)
                }
                (Domain::Int32, E::Generic)
                    if crate::kernel::is_sign_cast32(source, destination) =>
                {
                    self.interval(domain, value)
                }
                (Domain::Int32, E::UInt32From64) => {
                    let (lo, hi) = self.interval(word_domain_view(value), value);
                    wrap_interval(domain, lo, hi)
                }
                (Domain::Int64, E::Int64From32) => self.interval(Domain::Int32, value),
                (Domain::UInt64, E::UInt64From32) => self.interval(Domain::UInt32, value),
                (Domain::Int64 | Domain::UInt64, E::Generic)
                    if matches!(source, M::Int64 | M::UInt64)
                        && matches!(destination, M::Int64 | M::UInt64) =>
                {
                    let (lo, hi) = self.interval(
                        if source == M::Int64 {
                            Domain::Int64
                        } else {
                            Domain::UInt64
                        },
                        value,
                    );
                    wrap_interval(domain, lo, hi)
                }
                (Domain::UInt64, E::UInt64FromInt64) => {
                    let (lo, hi) = self.interval(Domain::Int64, value);
                    wrap_interval(domain, lo, hi)
                }
                (Domain::Int64, E::Int64FromUInt32) => {
                    let (lo, hi) = self.interval(Domain::Int32, value);
                    if lo >= 0 {
                        (lo, hi)
                    } else if hi < 0 {
                        (lo + (1 << 32), hi + (1 << 32))
                    } else {
                        (0, (1 << 32) - 1)
                    }
                }
                _ => return domain.range(),
            }
        } else if let Some((ty, op, [a, b])) = term.binary() {
            if !binary_domain(domain, ty) {
                return domain.range();
            }
            match op {
                Op::Add => {
                    let (a0, a1) = self.interval(domain, a);
                    let (b0, b1) = self.interval(domain, b);
                    (a0 + b0, a1 + b1)
                }
                Op::Subtract => {
                    if domain == Domain::UInt64
                        && let Some((M::UInt64, Op::Remainder, [x, k])) = b.binary()
                        && Key::for_format(M::UInt64, a) == Key::for_format(M::UInt64, x)
                    {
                        let (a0, a1) = self.interval(domain, a);
                        let (k0, k1) = self.interval(domain, k);
                        if k0 < 1 {
                            return domain.range();
                        }
                        if k0 == k1 {
                            (a0 / k0 * k0, a1 / k0 * k0)
                        } else {
                            ((a0 - (k1 - 1)).max(0), a1)
                        }
                    } else {
                        self.difference(domain, a, b)
                    }
                }
                Op::Multiply if domain != Domain::UInt64 => {
                    let (a0, a1) = self.interval(domain, a);
                    let (b0, b1) = self.interval(domain, b);
                    let p = [a0 * b0, a0 * b1, a1 * b0, a1 * b1];
                    (*p.iter().min().unwrap(), *p.iter().max().unwrap())
                }
                Op::Divide | Op::Remainder if domain == Domain::Int32 && ty == M::UInt32 => {
                    let (lo, hi) = self.interval(domain, a);
                    let (a0, a1) = wrap_range((0, (1 << 32) - 1), lo, hi);
                    let (lo, hi) = self.interval(domain, b);
                    let (b0, b1) = wrap_range((0, (1 << 32) - 1), lo, hi);
                    if b0 < 1 {
                        return domain.range();
                    }
                    let (lo, hi) = if op == Op::Divide {
                        (a0 / b1, a1 / b0)
                    } else if a0 == a1 && b0 == b1 {
                        (a0 % b0, a0 % b0)
                    } else {
                        (0, a1.min(b1 - 1))
                    };
                    wrap_interval(domain, lo, hi)
                }
                Op::Divide | Op::Remainder => {
                    let (a0, a1) = self.interval(domain, a);
                    let (b0, b1) = self.interval(domain, b);
                    if b0 <= 0 && b1 >= 0 {
                        return domain.range();
                    }
                    if domain == Domain::UInt64 {
                        if op == Op::Divide {
                            (a0 / b1, a1 / b0)
                        } else if a0 == a1 && b0 == b1 {
                            (a0 % b0, a0 % b0)
                        } else {
                            (0, a1.min(b1 - 1))
                        }
                    } else if op == Op::Divide {
                        let q = [a0 / b0, a0 / b1, a1 / b0, a1 / b1];
                        (*q.iter().min().unwrap(), *q.iter().max().unwrap())
                    } else {
                        let bound = b0.abs().max(b1.abs()) - 1;
                        if a0 == a1 && b0 == b1 {
                            (a0 % b0, a0 % b0)
                        } else if a0 >= 0 {
                            (0, a1.min(bound))
                        } else if a1 <= 0 {
                            (a0.max(-bound), 0)
                        } else {
                            (-bound, bound)
                        }
                    }
                }
                Op::BitwiseXor if sign_flip_view(domain, term).is_some() => {
                    let base = sign_flip_view(domain, term).unwrap();
                    let (lo, hi) = self.interval(domain, base);
                    if lo >= 0 || hi < 0 {
                        let (a, b) = (flip_sign(domain, lo), flip_sign(domain, hi));
                        (a.min(b), a.max(b))
                    } else {
                        return domain.range();
                    }
                }
                Op::BitwiseAnd => {
                    let Some((mask, value)) = constant_view(domain, b)
                        .map(|k| (k, a))
                        .or_else(|| constant_view(domain, a).map(|k| (k, b)))
                        .filter(|(mask, _)| *mask >= 0)
                    else {
                        return domain.range();
                    };
                    let (lo, hi) = self.interval(domain, value);
                    if lo == hi {
                        (lo & mask, lo & mask)
                    } else if lo < 0 {
                        (0, mask)
                    } else {
                        (0, hi.min(mask))
                    }
                }
                _ => return domain.range(),
            }
        } else {
            return domain.range();
        };
        let (min, max) = domain.range();
        if result.0 >= min && result.1 <= max {
            result
        } else {
            (min, max)
        }
    }
}
fn word_domain_view(term: V<'_>) -> Domain {
    if matches!(
        term.written_literal_bits(),
        Some((crate::kernel::MachineIntegerType::UInt64, _))
    ) || matches!(
        term.binary(),
        Some((
            MachineIntegerType::UInt64,
            MachineBinaryOp::Add
                | MachineBinaryOp::Subtract
                | MachineBinaryOp::Multiply
                | MachineBinaryOp::Divide
                | MachineBinaryOp::Remainder
                | MachineBinaryOp::BitwiseAnd
                | MachineBinaryOp::BitwiseOr
                | MachineBinaryOp::BitwiseXor,
            _
        ))
    ) || matches!(
        term.cast(),
        Some((
            E::UInt64From32 | E::UInt64FromInt32 | E::UInt64FromInt64,
            _,
            _,
            _
        ))
    ) || matches!(
        term.unary(),
        Some((MachineIntegerType::UInt64, MachineUnaryOp::BitwiseNot, _))
    ) {
        Domain::UInt64
    } else {
        Domain::Int64
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::machine_integer::{Operation as Op, definedness::OverflowQueryView};
    use crate::kernel::{
        KernelTerm, KernelTermExport, KernelType, MachineCastSpelling, SharedMachineIntegerTerm,
        StoredConditionTerm, Variable,
    };

    fn typed_variable(format: MachineIntegerType, id: u64) -> KernelTerm {
        KernelTerm::variable(KernelType::Program(format.program_type()), Variable(id))
    }

    /// A literal of `format`: an `int32` one for both 32-bit formats.
    fn literal(format: MachineIntegerType, value: i64) -> KernelTerm {
        if format.bits() == 32 {
            KernelTerm::int32_literal(value as u32)
        } else {
            KernelTerm::machine_word(format, u128::from(value as u64))
        }
    }

    /// The unfolded node `a op b` at `format`, its operands read at `format`.
    fn binary(
        format: MachineIntegerType,
        op: MachineBinaryOp,
        a: &KernelTerm,
        b: &KernelTerm,
    ) -> KernelTerm {
        KernelTerm::machine_binary_shared(
            format,
            op,
            [a, b].map(|term| term.with_machine_observation_type(format)),
        )
    }

    /// C's arithmetic `a op b` at `format`, with its constructor's folds.
    fn folded(
        format: MachineIntegerType,
        op: MachineBinaryOp,
        a: &KernelTerm,
        b: &KernelTerm,
    ) -> KernelTerm {
        KernelTerm::machine_binary_folded(format, op, [V::Shared(a), V::Shared(b)])
    }

    /// The program's comparison of `a` and `b` at `format`.
    fn compare(
        format: MachineIntegerType,
        relation: CompareRelation,
        a: &KernelTerm,
        b: &KernelTerm,
    ) -> StoredConditionTerm {
        StoredConditionTerm::machine_compare_views(format, relation, [V::Shared(a), V::Shared(b)])
    }

    fn word32(relation: CompareRelation, a: &KernelTerm, b: &KernelTerm) -> StoredConditionTerm {
        StoredConditionTerm::word32_compare_views(
            MachineIntegerType::Int32,
            relation,
            [V::Shared(a), V::Shared(b)],
        )
    }

    #[test]
    fn named_read_bounds_are_available_to_structural_indices() {
        use crate::kernel::{
            Address, LoadKind, SymbolicMemory, VerificationSession, intern_memory,
        };
        let _session = VerificationSession::enter();
        let int32 = MachineIntegerType::Int32;
        let address = Address::symbolic(Variable(998_301));
        let memory = intern_memory(SymbolicMemory::new());
        let name = crate::kernel::eval::load_variable_for_cell(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &address,
            LoadKind::Int32,
        );
        let read = StoredConditionTerm::written_comparison_read_operand(
            int32,
            &crate::kernel::eval::registered_load_read_for_variable(&name).unwrap(),
        );
        let named = KernelTerm::variable(KernelType::Program(int32.program_type()), name);
        let lower = typed_variable(int32, 998_302);
        let upper = typed_variable(int32, 998_303);
        let equal = word32(CompareRelation::Equal, &named, &lower);
        let bound = word32(CompareRelation::LessThan, &lower, &upper);
        for facts in [
            [equal.clone(), bound.clone()],
            [bound.clone(), equal.clone()],
        ] {
            let mut graph = DifferenceGraph::new();
            for fact in facts {
                graph.assume_stored_condition(&fact, true);
            }
            for index in [&named, &read] {
                assert_eq!(
                    graph.decide_stored(&word32(CompareRelation::LessEqual, &lower, index)),
                    Some(true)
                );
                assert_eq!(
                    graph.decide_stored(&word32(CompareRelation::LessThan, index, &upper)),
                    Some(true)
                );
            }
            let shared = SharedMachineIntegerTerm::from_shared(int32, read.clone()).unwrap();
            assert_eq!(
                graph.decide_word_equality_views(shared.operand_view(), V::Shared(&lower)),
                Some(true)
            );
            let changed = intern_memory(memory.memory().clone().store(
                address.clone(),
                crate::kernel::test_terms::int32_literal_value(17),
            ));
            let other = KernelTerm::scalar_read_descriptor(
                int32,
                &crate::kernel::ProgramPoint::at(&changed),
                &address,
                LoadKind::Int32,
            )
            .unwrap();
            assert_eq!(
                graph.decide_stored(&word32(CompareRelation::LessThan, &other, &upper)),
                None
            );
            assert_eq!(
                graph.decide_stored(&word32(CompareRelation::LessThan, &read, &lower)),
                Some(false)
            );
        }
    }

    #[test]
    fn graph_overflow_views_keep_chained_bounds_and_unknown_answers() {
        let _session = crate::kernel::VerificationSession::enter();
        for ty in [MachineIntegerType::Int32, MachineIntegerType::Int64] {
            let word = |value: i64| literal(ty, value);
            let x = typed_variable(ty, 997801);
            let n = typed_variable(ty, 997802);
            let twice = binary(ty, MachineBinaryOp::Multiply, &word(2), &x);
            let limit = if ty == MachineIntegerType::Int32 {
                1073741823
            } else {
                100
            };
            let mut bounded = DifferenceGraph::new();
            for condition in [
                compare(ty, CompareRelation::LessEqual, &word(0), &x),
                compare(ty, CompareRelation::LessThan, &x, &n),
                compare(ty, CompareRelation::LessEqual, &n, &word(limit)),
            ] {
                bounded.assume_stored_condition(&condition, true);
            }
            for (graph, bounded) in [(DifferenceGraph::new(), false), (bounded, true)] {
                for (operation, left, right) in [
                    (Op::Add, twice.clone(), word(2)),
                    (Op::Subtract, twice.clone(), twice.clone()),
                    (Op::Multiply, x.clone(), word(2)),
                ] {
                    let expected = (bounded || operation == Op::Subtract).then_some(false);
                    let shared = |root: KernelTerm| {
                        SharedMachineIntegerTerm::from_shared(
                            ty,
                            root.with_machine_observation_type(ty),
                        )
                        .unwrap()
                    };
                    let (a, b) = (shared(left), shared(right));
                    let query = OverflowQueryView::from_operands(
                        ty,
                        operation,
                        [a.operand_view(), b.operand_view()],
                    )
                    .unwrap();
                    let before = KernelTermExport::machine_export_count();
                    assert_eq!(graph.decide_overflow_query(&query), expected);
                    assert_eq!(KernelTermExport::machine_export_count(), before);
                    assert!(!a.has_boxed_operand());
                    assert!(!b.has_boxed_operand());
                }
            }
        }
    }

    #[test]
    fn graph_interval_selects_the_arm_of_a_stored_overflow_guard() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let x = typed_variable(ty, 997803);
        let product = folded(ty, MachineBinaryOp::Multiply, &x, &literal(ty, 2));
        let guard = KernelTerm::boolean_overflow_raw(
            ty,
            OverflowOperation::Add,
            [product, KernelTerm::int32_literal(2)],
        );
        let conditional = KernelTerm::machine_if_shared(
            ty,
            [
                guard.clone(),
                KernelTerm::int32_literal(3),
                KernelTerm::int32_literal(9),
            ],
        );
        let before = KernelTermExport::machine_export_count();
        let mut graph = DifferenceGraph::new();
        let view = V::Shared(&conditional);
        assert_eq!(Query::new(&graph).interval(Domain::Int32, view), (3, 9));
        graph.assume_stored_condition(
            &StoredConditionTerm::from_root(guard.clone()).unwrap(),
            false,
        );
        assert_eq!(Query::new(&graph).interval(Domain::Int32, view), (9, 9));
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }

    /// With `2 <= x <= 4`, each operation of `x` and 3, at either 32-bit
    /// signedness, and each widening of `x` has the interval its operands
    /// give it (the bitwise operations are not bounded), and reading it
    /// exports nothing.
    #[test]
    fn graph_interval_views_match_native_operations_and_casts() {
        let _session = crate::kernel::VerificationSession::enter();
        let int32 = MachineIntegerType::Int32;
        let x = typed_variable(int32, 997811);
        let mut graph = DifferenceGraph::new();
        graph.assume_stored_condition(
            &word32(CompareRelation::LessEqual, &literal(int32, 2), &x),
            true,
        );
        graph.assume_stored_condition(
            &word32(CompareRelation::LessEqual, &x, &literal(int32, 4)),
            true,
        );
        let unbounded = Domain::Int32.range();
        let mut cases = Vec::new();
        for (op, expected) in [
            (MachineBinaryOp::Add, (5, 7)),
            (MachineBinaryOp::Subtract, (-1, 1)),
            (MachineBinaryOp::Multiply, (6, 12)),
            (MachineBinaryOp::Divide, (0, 1)),
            (MachineBinaryOp::Remainder, (0, 2)),
            (MachineBinaryOp::BitwiseAnd, (0, 3)),
            (MachineBinaryOp::BitwiseXor, unbounded),
        ] {
            for ty in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
                let root = binary(ty, op, &x, &literal(int32, 3));
                cases.push((Domain::Int32, root, expected));
            }
        }
        // A negative mask keeps the sign bit, so it bounds nothing.
        let kept_sign = binary(int32, MachineBinaryOp::BitwiseAnd, &x, &literal(int32, -4));
        cases.push((Domain::Int32, kept_sign, unbounded));
        let cast = |spelling: MachineCastSpelling| {
            let (source, destination) = spelling.legacy_formats().unwrap();
            KernelTerm::machine_cast_shared(
                spelling,
                source,
                destination,
                x.with_machine_observation_type(source),
            )
        };
        cases.extend([
            (
                Domain::Int64,
                cast(MachineCastSpelling::Int64From32),
                (2, 4),
            ),
            (
                Domain::Int64,
                cast(MachineCastSpelling::Int64FromUInt32),
                (2, 4),
            ),
            (
                Domain::UInt64,
                cast(MachineCastSpelling::UInt64From32),
                (2, 4),
            ),
        ]);
        for (domain, root, expected) in cases {
            let before = KernelTermExport::machine_export_count();
            let mut query = Query::new(&graph);
            assert_eq!(
                query.interval(domain, V::Shared(&root)),
                expected,
                "{domain:?} {root:?}"
            );
            assert_eq!(KernelTermExport::machine_export_count(), before);
        }
    }

    #[test]
    fn graph_overflow_views_reuse_original_compound_nodes_in_one_branch() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let x = typed_variable(ty, 997821);
        let y = typed_variable(ty, 997822);
        let product = folded(ty, MachineBinaryOp::Multiply, &x, &y);
        let roots = [product.clone(), y.clone()];
        let predicate = |arguments| {
            StoredConditionTerm::from_root(KernelTerm::boolean_overflow_raw(
                ty,
                OverflowOperation::Add,
                arguments,
            ))
            .unwrap()
        };
        let source = predicate(roots.clone());
        let [left, right] = roots;
        let swapped = predicate([right, left]);
        let before = KernelTermExport::machine_export_count();
        let parent = DifferenceGraph::new();
        let mut child = parent.clone();
        child.assume_stored_condition(&source, false);
        assert_eq!(child.decide_stored(&swapped), Some(false));
        assert_eq!(parent.decide_stored(&swapped), None);

        assert_eq!(KernelTermExport::machine_export_count(), before);
        let shared =
            |root: &KernelTerm| SharedMachineIntegerTerm::from_shared(ty, root.clone()).unwrap();
        let (a, b) = (shared(&product), shared(&y));
        let query =
            OverflowQueryView::from_operands(ty, Op::Add, [a.operand_view(), b.operand_view()])
                .unwrap();
        let before = KernelTermExport::machine_export_count();
        assert_eq!(parent.decide_overflow_query(&query), None);
        assert_eq!(child.decide_overflow_query(&query), Some(false));
        assert_eq!(parent.decide_overflow_query(&query), None);
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }

    #[test]
    fn shared_graph_order_preserves_direct_edges_and_negative_answers() {
        use crate::kernel::machine_integer::comparison::condition_for_operand_views;
        let _session = crate::kernel::VerificationSession::enter();
        for ty in crate::kernel::machine_integer::FORMATS_32_64 {
            let left = binary(
                ty,
                MachineBinaryOp::Add,
                &typed_variable(ty, 997851),
                &literal(ty, 2),
            );
            let right = typed_variable(ty, 997852);
            let mut graph = DifferenceGraph::new();
            graph.assume_stored_condition(
                &compare(ty, CompareRelation::LessThan, &left, &right),
                true,
            );
            for relation in [
                CompareRelation::LessThan,
                CompareRelation::LessEqual,
                CompareRelation::GreaterThan,
                CompareRelation::GreaterEqual,
            ] {
                let constructed = compare(ty, relation, &left, &right);
                let observed = condition_for_operand_views(
                    ty,
                    relation,
                    [V::Shared(&left), V::Shared(&right)],
                );
                let view = crate::kernel::machine_integer::comparison::comparison_field_view(
                    observed.producer_view(),
                    true,
                )
                .unwrap();
                let before = KernelTermExport::machine_export_count();
                let expected = Some(matches!(
                    relation,
                    CompareRelation::LessThan | CompareRelation::LessEqual
                ));
                assert_eq!(
                    graph.decide_shared_order(&view),
                    expected,
                    "{ty:?} {relation:?}"
                );
                assert_eq!(graph.decide_stored(&constructed), expected);
                assert_eq!(
                    graph.decide_comparison_operands(
                        ty,
                        relation,
                        [V::Shared(&left), V::Shared(&right)]
                    ),
                    expected,
                );
                assert_eq!(KernelTermExport::machine_export_count(), before);
            }
        }
    }

    #[test]
    fn shared_order_admission_matches_native_and_invalidates_only_its_branch() {
        use crate::kernel::machine_integer::comparison::condition_for_operand_views;
        let _session = crate::kernel::VerificationSession::enter();
        for ty in crate::kernel::machine_integer::FORMATS_32_64 {
            let left = binary(
                ty,
                MachineBinaryOp::Multiply,
                &typed_variable(ty, 997861),
                &literal(ty, 3),
            );
            let right = typed_variable(ty, 997862);
            for truth in [false, true] {
                let source = condition_for_operand_views(
                    ty,
                    CompareRelation::LessThan,
                    [V::Shared(&left), V::Shared(&right)],
                );
                let query = crate::kernel::machine_integer::comparison::comparison_field_view(
                    source.producer_view(),
                    true,
                )
                .unwrap();
                let parent = DifferenceGraph::new();
                let exports = KernelTermExport::machine_export_count();
                assert_eq!(parent.decide_shared_order(&query), None);
                let mut child = parent.clone();
                child.assume_stored_condition(&source, truth);
                let mut constructed = DifferenceGraph::new();
                constructed.assume_stored_condition(
                    &compare(ty, CompareRelation::LessThan, &left, &right),
                    truth,
                );
                assert_eq!(child.decide_shared_order(&query), Some(truth));
                assert_eq!(constructed.decide_shared_order(&query), Some(truth));
                assert_eq!(parent.decide_shared_order(&query), None);
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/kernel/difference_graph/operand_views/tests.rs");
    }
}
