use super::*;
use crate::kernel::MachineCastSpelling;

use crate::kernel::constant_i64;
use crate::kernel::{CompareRelation, MachineIntegerType, MachineOperandView, OverflowOperation};

fn is_int32_literal(operand: MachineOperandView<'_>, value: i32) -> bool {
    operand.written_literal_bits() == Some((MachineIntegerType::Int32, u128::from(value as u32)))
}

#[cfg(any(test, feature = "test-support"))]
thread_local! {
    static SIGNED_INTERVAL_FALLBACK_FACT_VISITS: Cell<usize> = const { Cell::new(0) };
}

impl PureFactContext {
    #[cfg(test)]
    fn reset_signed_interval_fallback_fact_visits() {
        SIGNED_INTERVAL_FALLBACK_FACT_VISITS.with(|visits| visits.set(0));
    }

    #[cfg(test)]
    fn signed_interval_fallback_fact_visits() -> usize {
        SIGNED_INTERVAL_FALLBACK_FACT_VISITS.with(Cell::get)
    }

    /// The range of `term` that its own recorded constant order bounds give,
    /// read from the maintained extrema at the term's canonical form: one
    /// keyed lookup, no chain, no scan of its bound bucket. `None` when no
    /// constant bound is filed there. For a caller that runs per cell and
    /// may not search; [`Self::signed_interval_view`] performs general
    /// reconstruction. `unsigned` reads the unsigned 32-bit extrema, which
    /// are maintained separately from signed facts.
    pub(in crate::kernel) fn indexed_constant_interval_view(
        &self,
        term: MachineOperandView<'_>,
        unsigned: bool,
    ) -> Option<(i64, i64)> {
        self.checked_order_bounds.interval_view(term, unsigned)
    }

    pub(in crate::kernel) fn indexed_signed_wide_constant_interval_view(
        &self,
        term: MachineOperandView<'_>,
    ) -> Option<(i64, i64)> {
        self.checked_order_bounds.signed_wide_interval_view(term)
    }

    /// The range of an unsigned 64-bit element index from its indexed
    /// bounds: a zero-extended unsigned word of at most 32 bits is in its
    /// word's unsigned range, any other index in `[0, upper]` by its own
    /// recorded upper bound. One keyed lookup per operand; `None` when no
    /// bound is recorded.
    pub(in crate::kernel) fn unsigned_wide_index_interval_view(
        &self,
        index: MachineOperandView<'_>,
    ) -> Option<(i64, i64)> {
        if let Some((_, source, MachineIntegerType::UInt64, word)) = index.cast()
            && !source.is_signed()
            && source.bits() <= 32
        {
            return Some(self.widened_unsigned_interval(word, |_, _| {}));
        }
        let upper = self.indexed_unsigned_wide_upper_bound_view(index)?;
        Some((0, i64::try_from(upper).ok()?))
    }

    /// The range of a byte displacement, from the constant or the recorded
    /// constant bounds of each index in it. Keyed lookups per index.
    pub(in crate::kernel) fn indexed_byte_displacement(
        &self,
        offset: &crate::kernel::AddressOffset,
    ) -> Option<(i64, i64)> {
        use crate::kernel::{OffsetTree, OffsetView};
        let (byte_width, range) = match offset.view() {
            OffsetView::Constant(bytes) => return Some((bytes, bytes)),
            OffsetView::Variable(_) => return None,
            OffsetView::Add(left, right) => {
                let left = self.indexed_byte_displacement(left)?;
                let right = self.indexed_byte_displacement(right)?;
                return Some((left.0.checked_add(right.0)?, left.1.checked_add(right.1)?));
            }
            OffsetView::Int32Scaled { index, byte_width } => {
                let term = index.operand_view();
                // `p - n` is the index `0 - n`, whose bounds are those of `n`.
                let subtracted = match term.binary() {
                    Some((MachineIntegerType::Int32, MachineBinaryOp::Subtract, [zero, by]))
                        if is_int32_literal(zero, 0) =>
                    {
                        Some(by)
                    }
                    _ => None,
                };
                let term = subtracted.unwrap_or(term);
                let range = match self.equality_graph.scalar_normalization_class_view(term) {
                    Some((_, SignedConstantResolution::Known(value))) => Some((value, value)),
                    _ => self.indexed_constant_interval_view(term, false),
                };
                let range = match subtracted {
                    // `0 - n` wraps at the least `int` alone.
                    Some(_) => range
                        .filter(|(low, _)| *low > i64::from(i32::MIN))
                        .map(|(low, high)| (-high, -low)),
                    None => range,
                };
                (byte_width, range)
            }
            OffsetView::Int64Scaled {
                index,
                byte_width,
                unsigned,
            } => {
                let term = index.operand_view();
                let constant = self.equality_graph.uint64_constant_view(term);
                let range = match constant {
                    Some(value) if unsigned => i64::try_from(value).ok().map(|v| (v, v)),
                    Some(value) => Some((value as i64, value as i64)),
                    None if unsigned => self.unsigned_wide_index_interval_view(term),
                    None => self.indexed_signed_wide_constant_interval_view(term),
                };
                (byte_width, range)
            }
        };
        let (low, high) = range?;
        let (first, second) = (low.checked_mul(byte_width)?, high.checked_mul(byte_width)?);
        Some((first.min(second), first.max(second)))
    }

    pub(in crate::kernel) fn indexed_unsigned_wide_upper_bound_view(
        &self,
        term: MachineOperandView<'_>,
    ) -> Option<u64> {
        self.checked_order_bounds.unsigned_wide_upper_view(term)
    }

    pub(in crate::kernel) fn decide_from_overflow_facts(
        &self,
        condition: &StoredConditionTerm,
    ) -> Option<bool> {
        if let Some(value) = self.exact_condition_value(condition) {
            return Some(value);
        }
        self.decide_positive_decrement(condition.operand_view())
    }

    pub(super) fn decide_positive_decrement(
        &self,
        condition: BooleanOperandView<'_>,
    ) -> Option<bool> {
        let base = crate::kernel::machine_integer::comparison::positive_decrement_base(condition)?;
        let zero = int32_word(0);
        let zero = MachineOperandView::Shared(&zero);
        (self.has_written_operand_comparison(
            MachineIntegerType::Int32,
            CompareRelation::GreaterThan,
            base,
            zero,
            true,
        ) || self.has_lower_bound_above_views(base, zero))
        .then_some(true)
    }

    pub(super) fn decide_overflow_operands(
        &self,
        format: MachineIntegerType,
        operation: OverflowOperation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Option<bool> {
        use crate::kernel::machine_integer::Operation;
        if let Some(operation) = Operation::from_overflow(operation) {
            return self.decide_ring_overflow(format, operation, operands);
        }
        match (format, operation) {
            (_, OverflowOperation::Divide) => self.decide_division_overflow(format, operands),
            (MachineIntegerType::Int32, OverflowOperation::ShiftLeft) => {
                self.decide_left_shift_overflow(operands)
            }
            _ => None,
        }
    }

    fn decide_left_shift_overflow(
        &self,
        [left, right]: [MachineOperandView<'_>; 2],
    ) -> Option<bool> {
        if is_int32_literal(left, 0) || is_int32_literal(right, 0) {
            return Some(false);
        }
        let count = right.word32_constant()?;
        if count >= 32 {
            return None;
        }
        let (zero, limit) = (int32_word(0), int32_word(i32::MAX >> count));
        let (zero, limit) = (
            MachineOperandView::Shared(&zero),
            MachineOperandView::Shared(&limit),
        );
        let format = MachineIntegerType::Int32;
        ((self.decide_written_operand_comparison(
            format,
            CompareRelation::GreaterEqual,
            left,
            zero,
        ) == Some(true)
            || self.has_lower_bound_at_or_above_views(left, zero))
            && (self.decide_written_operand_comparison(
                format,
                CompareRelation::LessEqual,
                left,
                limit,
            ) == Some(true)
                || self.has_upper_bound_at_or_below_views(left, limit)))
        .then_some(false)
    }

    fn decide_division_overflow(
        &self,
        format: MachineIntegerType,
        [left, right]: [MachineOperandView<'_>; 2],
    ) -> Option<bool> {
        if format == MachineIntegerType::Int64 {
            // The 64-bit guard also includes division by zero.
            let (a, _) = self
                .int64_interval_view(left)
                .unwrap_or((i64::MIN, i64::MAX));
            let (c, d) = self
                .int64_interval_view(right)
                .unwrap_or((i64::MIN, i64::MAX));
            return ((c > 0 || d < 0) && (a > i64::MIN || c > -1 || d < -1)).then_some(false);
        }
        if format != MachineIntegerType::Int32 {
            return None;
        }
        // The 32-bit guard tests only MIN / -1. Zero is checked separately.
        let (min, minus_one) = (int32_word(i32::MIN), int32_word(-1));
        let (min, minus_one) = (
            MachineOperandView::Shared(&min),
            MachineOperandView::Shared(&minus_one),
        );
        if is_int32_literal(right, -1) {
            return self.decide_written_operand_comparison(
                format,
                CompareRelation::Equal,
                left,
                min,
            );
        }
        if is_int32_literal(left, i32::MIN) {
            return self.decide_written_operand_comparison(
                format,
                CompareRelation::Equal,
                right,
                minus_one,
            );
        }
        if left
            .written_word32()
            .is_some_and(|word| word != i32::MIN as u32)
            || right.written_word32().is_some_and(|word| word != u32::MAX)
        {
            return Some(false);
        }
        let full_range = (i64::from(i32::MIN), i64::from(i32::MAX));
        let (a, b) = self
            .signed_interval_past_exclusions_view(left)
            .unwrap_or(full_range);
        let (c, d) = self
            .signed_interval_past_exclusions_view(right)
            .unwrap_or(full_range);
        if a > full_range.0 || c > -1 || d < -1 {
            return Some(false);
        }
        if a == b && c == d {
            return Some(true);
        }
        // A disequality can exclude -1 even in the middle of the divisor range.
        let excluded =
            self.has_written_operand_comparison(format, CompareRelation::Equal, left, min, false)
                || self.has_written_operand_comparison(
                    format,
                    CompareRelation::Equal,
                    right,
                    minus_one,
                    false,
                )
                || self.divide_overflow_excluded_by_disjunction([left, right]);
        excluded.then_some(false)
    }

    /// The original legacy premise for this shared query, selected by its
    /// format, operation, operand identities and polarity.
    pub(in crate::kernel) fn stated_overflow_source(
        &self,
        query: &crate::kernel::machine_integer::definedness::OverflowQueryView,
        truth: bool,
    ) -> Option<&Proposition> {
        self.observation_comparisons.overflow_source(
            query.format,
            query.operation_kind(),
            query
                .operands
                .each_ref()
                .map(|operand| operand.operand_view()),
            truth,
        )
    }

    /// The same membership judgment as `contains_known` on a legacy overflow
    /// predicate, without constructing that predicate. This does not perform
    /// interval reasoning or discharge a new arithmetic obligation.
    pub(in crate::kernel) fn contains_known_overflow_query(
        &self,
        query: &crate::kernel::machine_integer::definedness::OverflowQueryView,
        truth: bool,
    ) -> bool {
        if self.equality_graph.has_scalar_constant_conflict() {
            return true;
        }
        if let Some(source) = self.stated_overflow_source(query, truth) {
            record_implicit_consulted_premises(self, source);
            return true;
        }
        query.format == MachineIntegerType::Int32
            && query.operation == crate::kernel::machine_integer::Operation::Add
            && self.equality_graph.knows_int32_add_overflow_views(
                query
                    .operands
                    .each_ref()
                    .map(|operand| operand.operand_view()),
                truth,
            )
    }

    pub(in crate::kernel) fn knows_operation_range_bound(
        &self,
        bound: &crate::kernel::machine_integer::identity::IntegerOperationRangeBound,
    ) -> bool {
        bound
            .stating_facts()
            .iter()
            .any(|fact| self.contains_known(fact))
            || bound
                .overflow_query()
                .is_some_and(|query| self.contains_known_overflow_query(&query, false))
    }

    /// Ordinary bounds and legacy predicates ask the same arithmetic query.
    /// Only the original operands and their indexed ranges are inspected.
    pub(in crate::kernel) fn decide_overflow_query(
        &self,
        query: &crate::kernel::machine_integer::definedness::OverflowQueryView,
    ) -> Option<bool> {
        let operands = query
            .operands
            .each_ref()
            .map(|operand| operand.operand_view());
        // Written operands and literal or variable roots keep their atomic
        // decision route without traversing a shared operand's children.
        let atomic = |operand: MachineOperandView<'_>| {
            operand.written_literal_bits().is_some() || operand.variable().is_some()
        };
        if operands.into_iter().all(atomic) {
            // Atomic and written inputs retain the full decision pipeline,
            // including read-over-write and simplification when the graph is inconclusive.
            let condition = StoredConditionTerm::written_overflow(
                query.format,
                query.operation_kind(),
                operands,
            );
            return self.decide_unrecorded(condition.producer_view());
        }
        if let Some(value) = self
            .difference_graph
            .built()
            .and_then(|graph| graph.decide_overflow_query(query))
        {
            if let Some(source) = self.stated_overflow_source(query, value) {
                record_implicit_consulted_premises(self, source);
            }
            return Some(value);
        }
        let bounds = query.bounds();
        if bounds.iter().all(|bound| {
            let Proposition::ConditionIs(condition, true) = bound else {
                return false;
            };
            Self::decide_intrinsic_operand(condition.producer_view()) == Some(true)
                || integer_order_spellings(condition).any(|condition| {
                    self.contains_known(&Proposition::condition_is(condition, true))
                })
        }) {
            for bound in &bounds {
                record_implicit_consulted_premises(self, bound);
            }
            return Some(false);
        }
        let operation = query.operation_kind();
        for truth in [true, false] {
            if let Some(source) = self.stated_overflow_source(query, truth) {
                record_implicit_consulted_premises(self, source);
                return Some(truth);
            }
        }
        // A retained fold may be an operand of another partial
        // operation. Check its exact value before applying the same domain rules.
        let mut fold_reads = std::collections::HashMap::new();
        let reduced = operands.map(|operand| {
            if !matches!(operand, MachineOperandView::Shared(root) if root.has_machine_folds()) {
                return None;
            }
            crate::kernel::KernelFold::reduce_bounded_int32_in(
                &operand.retain(query.format),
                &mut fold_reads,
            )
        });
        let operands = std::array::from_fn(|index| {
            reduced[index]
                .as_ref()
                .map(MachineOperandView::Shared)
                .unwrap_or(operands[index])
        });
        // A query whose operands normalize to constants folds. Construct
        // only those two literals, never their trees.
        let literal = |operand: MachineOperandView<'_>| {
            if let Some((format, bits)) = operand.written_literal_bits() {
                return Some(KernelTerm::machine_word(format, bits));
            }
            let word = |bits: u128| Some(KernelTerm::machine_word(query.format, bits));
            match query.format {
                MachineIntegerType::Int32 if operand.variable().is_some() => self
                    .indexed_exact_int32_constant_view(operand)
                    .and_then(|(value, source)| {
                        record_implicit_consulted_premises(self, &source);
                        word(u128::from(value as u32))
                    }),
                MachineIntegerType::Int32 => self
                    .known_signed_constant_after_normalization_view(operand)
                    .and_then(|value| word(u128::from(value as u32))),
                MachineIntegerType::Int64 => self
                    .wide_constant_from_equalities_view(operand)
                    .and_then(|value| word(u128::from(value))),
                _ => None,
            }
        };
        let literals = operands.map(literal);
        if let [Some(left), Some(right)] = &literals
            && let [Some(left), Some(right)] =
                [left, right].map(|word| MachineOperandView::Shared(word).written_literal())
            && let Some(value) = left.overflows(query.format, operation, &right)
        {
            return Some(value);
        }
        // A single constant alias also matters: for example, the increment
        // certificate recognizes a right operand known to be one.
        let operands = std::array::from_fn(|index| {
            literals[index]
                .as_ref()
                .map(MachineOperandView::Shared)
                .unwrap_or(operands[index])
        });
        self.decide_ring_overflow(query.format, query.operation, operands)
    }

    fn decide_ring_overflow(
        &self,
        format: MachineIntegerType,
        operation: crate::kernel::machine_integer::Operation,
        [left, right]: [MachineOperandView<'_>; 2],
    ) -> Option<bool> {
        use crate::kernel::machine_integer::{Operation as Op, Relation as R};
        let zero = int32_word(0);
        let zero = MachineOperandView::Shared(&zero);
        let known = |relation, a, b| self.has_operand_comparison(format, relation, a, b);
        let decide = |relation, a, b| self.decide_operand_comparison(format, relation, a, b);
        match (format, operation) {
            (MachineIntegerType::Int32, Op::Subtract) => {
                if decide(R::Equal, left, right) == Some(true) {
                    return Some(false);
                }
                let right_one = is_int32_literal(right, 1);
                if (known(R::LessEqual, zero, right) && known(R::LessEqual, right, left))
                    || (right_one
                        && (known(R::LessEqual, zero, left)
                            || self.has_lower_bound_at_or_above_views(left, zero)))
                {
                    return Some(false);
                }
                let minimum = int32_word(i32::MIN);
                if right_one && known(R::Less, MachineOperandView::Shared(&minimum), left) {
                    return Some(false);
                }
                let (a, b) = self.signed_interval_past_exclusions_view(left)?;
                let (c, d) = self.signed_interval_past_exclusions_view(right)?;
                (i128::from(i32::MIN) <= i128::from(a) - i128::from(d)
                    && i128::from(b) - i128::from(c) <= i128::from(i32::MAX))
                .then_some(false)
            }
            (MachineIntegerType::Int32, Op::Add) => {
                for value in [false, true] {
                    if self
                        .equality_graph
                        .knows_int32_add_overflow_views([left, right], value)
                        || self
                            .equality_graph
                            .knows_int32_add_overflow_views([right, left], value)
                    {
                        return Some(value);
                    }
                }
                if is_int32_literal(right, 1) {
                    let maximum = int32_word(i32::MAX);
                    let maximum = MachineOperandView::Shared(&maximum);
                    let strict = self.checked_order_bounds.strict_upper_view(left);
                    let direct = self.checked_order_bounds.upper_below_max_view(left);
                    if let Some(source) = strict.as_ref().or(direct.as_ref()) {
                        record_implicit_consulted_premises(self, source);
                    }
                    if strict.is_some()
                        || direct.is_some()
                        || known(R::Less, left, maximum)
                        || self.has_upper_bound_below_views(left, maximum)
                    {
                        return Some(false);
                    }
                }
                let (a, b) = self.signed_interval_view(left)?;
                let (c, d) = self.signed_interval_view(right)?;
                (a.checked_add(c)? >= i64::from(i32::MIN)
                    && b.checked_add(d)? <= i64::from(i32::MAX))
                .then_some(false)
            }
            (MachineIntegerType::Int32, Op::Multiply) => {
                let unit = |operand: MachineOperandView<'_>| {
                    matches!(
                        operand.written_literal_bits(),
                        Some((crate::kernel::MachineIntegerType::Int32, 0 | 1))
                    )
                };
                if unit(left) || unit(right) {
                    return Some(false);
                }
                let minimum = int32_word(i32::MIN);
                if is_int32_literal(right, -1) {
                    return decide(R::Equal, left, MachineOperandView::Shared(&minimum));
                }
                if is_int32_literal(left, -1) {
                    return decide(R::Equal, right, MachineOperandView::Shared(&minimum));
                }
                let (a, b) = self.signed_interval_view(left)?;
                let (c, d) = self.signed_interval_view(right)?;
                [
                    i128::from(a) * i128::from(c),
                    i128::from(a) * i128::from(d),
                    i128::from(b) * i128::from(c),
                    i128::from(b) * i128::from(d),
                ]
                .into_iter()
                .all(|value| i128::from(i32::MIN) <= value && value <= i128::from(i32::MAX))
                .then_some(false)
            }
            (MachineIntegerType::Int64, operation) => {
                if operation == Op::Subtract && decide(R::Equal, left, right) == Some(true) {
                    return Some(false);
                }
                let left = self
                    .int64_interval_view(left)
                    .unwrap_or((i64::MIN, i64::MAX));
                let right = self
                    .int64_interval_view(right)
                    .unwrap_or((i64::MIN, i64::MAX));
                match operation {
                    Op::Add => {
                        crate::kernel::primitives::int64_add_interval_fits(Some(left), Some(right))
                            .then_some(false)
                    }
                    Op::Subtract => crate::kernel::primitives::int64_subtract_interval_fits(
                        Some(left),
                        Some(right),
                    )
                    .then_some(false),
                    Op::Multiply => {
                        let (a, b, c, d) = (
                            i128::from(left.0),
                            i128::from(left.1),
                            i128::from(right.0),
                            i128::from(right.1),
                        );
                        [a * c, a * d, b * c, b * d]
                            .into_iter()
                            .all(|value| {
                                i128::from(i64::MIN) <= value && value <= i128::from(i64::MAX)
                            })
                            .then_some(false)
                    }
                }
            }
            _ => None,
        }
    }

    /// Whether an exact disjunction fact excludes the one operand pair at
    /// which `left / right` overflows: `left != INT_MIN or right != -1`, in
    /// either arm order, as `requires` and `have` record it (each arm a
    /// disequality, the disjunction kept whole as a proposition fact). Two
    /// keyed lookups in the proposition-fact set; no case split and no scan.
    pub(in crate::kernel) fn divide_overflow_excluded_by_disjunction(
        &self,
        [left, right]: [MachineOperandView<'_>; 2],
    ) -> bool {
        let differs = |term, value| {
            Proposition::condition_is(
                crate::kernel::machine_integer::comparison::condition_for_operand_views(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    [term, MachineOperandView::Shared(&int32_word(value))],
                ),
                false,
            )
        };
        let dividend_differs = differs(left, i32::MIN);
        let divisor_differs = differs(right, -1);
        crate::instrumentation::record_deterministic_work(2);
        self.contains_proposition_fact(&Proposition::Or(
            Box::new(dividend_differs.clone()),
            Box::new(divisor_differs.clone()),
        )) || self.contains_proposition_fact(&Proposition::Or(
            Box::new(divisor_differs),
            Box::new(dividend_differs),
        ))
    }

    pub(super) fn exact_signed_intervals_equal_views(
        &self,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> Option<bool> {
        let (left_lower, left_upper) = self.signed_interval_view(left)?;
        let (right_lower, right_upper) = self.signed_interval_view(right)?;
        (left_lower == left_upper && right_lower == right_upper)
            .then_some(left_lower == right_lower)
    }

    /// The range of an `int64` term: its width range from the root
    /// constructor, narrowed by the constant `int64` order bounds indexed
    /// under the term or its canonical alias. These are keyed lookups on the
    /// queried term only, never a scan of the context. A term with neither a
    /// width range nor an indexed bound on both sides has no interval.
    pub(super) fn decide_indexed_greater_equal(
        &self,
        condition: crate::kernel::BooleanOperandView<'_>,
    ) -> Option<bool> {
        use crate::kernel::machine_integer::{Relation, comparison::comparison_field_view};
        // Preserve the native dispatcher's original admission scope. Reading
        // every native `constant <= term` here would add checked work before
        // its existing literal/identity routes (including during setup).
        if let Some((_, relation, _)) = condition.comparison()
            && relation != CompareRelation::GreaterEqual
        {
            return None;
        }
        let view = comparison_field_view(condition, true)?;
        if view.format != MachineIntegerType::Int32 || view.relation != Relation::LessEqual {
            return None;
        }
        // Normalized `constant <= operand`, including the Integer observation
        // spelling, reads precisely the operand's maintained extrema.
        let constant = view.operands[0].operand_view().word32_constant()? as i32 as i64;
        let (lower, upper) =
            self.indexed_constant_interval_view(view.operands[1].operand_view(), false)?;
        if upper < constant {
            Some(false)
        } else if lower >= constant {
            Some(true)
        } else {
            None
        }
    }

    // A clear-sign-bit mask has a local range. Keep comparison terms intact
    // so explicit arithmetic proofs retain their original proposition shapes.
    pub(super) fn decide_masked_order(
        &self,
        condition: crate::kernel::BooleanOperandView<'_>,
    ) -> Option<bool> {
        use crate::kernel::MachineOperandView;
        use crate::kernel::machine_integer::{Relation, comparison::comparison_field_view};
        fn range(term: MachineOperandView<'_>) -> Option<(i64, i64)> {
            if let Some(value) = term.word32_constant() {
                let value = value as i32 as i64;
                return Some((value, value));
            }
            let (format, MachineBinaryOp::BitwiseAnd, [a, b]) = term.binary()? else {
                return None;
            };
            if format.bits() != 32 {
                return None;
            }
            let mask = a.word32_constant().or_else(|| b.word32_constant())?;
            (mask <= i32::MAX as u32).then_some((0, mask as i64))
        }
        let query = comparison_field_view(condition, true)?;
        if query.format != MachineIntegerType::Int32 {
            return None;
        }
        let strict = match query.relation {
            Relation::Less => true,
            Relation::LessEqual => false,
            _ => return None,
        };
        let ((llo, lhi), (rlo, rhi)) = (
            range(query.operands[0].operand_view())?,
            range(query.operands[1].operand_view())?,
        );
        if if strict { lhi < rlo } else { lhi <= rlo } {
            Some(true)
        } else if if strict { llo >= rhi } else { llo > rhi } {
            Some(false)
        } else {
            None
        }
    }

    // Bounds through zero extension preserve unsigned order, including the
    // upper half of u32. Read only the queried operand's indexed bounds.
    fn widened_unsigned_interval(
        &self,
        term: MachineOperandView<'_>,
        mut source: impl FnMut(MachineOperandView<'_>, bool),
    ) -> (i64, i64) {
        if let Some(value) = term.word32_constant() {
            return (value as i64, value as i64);
        }
        let mut range = (0, u32::MAX as i64);
        // The `uint32` widening of an unsigned 8- or 16-bit value is in its
        // source's range (the format's own range, no fact read).
        if let Some((MachineCastSpelling::Generic, source, _, _)) = term.cast()
            && source.bits() < 32
            && !source.is_signed()
        {
            range.1 = i64::try_from(source.bounds().1).unwrap_or(range.1);
        }
        if let Some((lo, hi)) = self.indexed_constant_interval_view(term, true) {
            source(term, true);
            range.0 = range.0.max(lo);
            range.1 = range.1.min(hi);
        }
        let sibling = Self::int32_widening_sibling_view(term);
        for term in std::iter::once(term).chain(sibling.as_ref().map(|s| s.operand_view())) {
            if let Some((lo, hi)) = self.indexed_constant_interval_view(term, false)
                && (lo >= 0 || range.1 <= i32::MAX as i64)
            {
                source(term, false);
                range.0 = range.0.max(lo);
                range.1 = range.1.min(hi);
            }
        }
        range
    }

    fn int32_widening_sibling_view(
        term: MachineOperandView<'_>,
    ) -> Option<crate::kernel::SharedMachineIntegerTerm> {
        use crate::kernel::{MachineCastSpelling as E, SharedMachineIntegerTerm};
        let (E::Generic, source, MachineIntegerType::UInt32, value) = term.cast()? else {
            return None;
        };
        if source.bits() >= 32 {
            return None;
        }
        let root = match value {
            MachineOperandView::Shared(root) => root.clone(),
        };
        Some(
            SharedMachineIntegerTerm::from_shared(
                MachineIntegerType::Int32,
                root.checking_machine_cast(source, MachineIntegerType::Int32),
            )
            .expect("shared cast operand"),
        )
    }

    fn widened_unsigned_operand_view(
        term: MachineOperandView<'_>,
    ) -> Option<Option<MachineOperandView<'_>>> {
        if let Some((MachineCastSpelling::Int64FromUInt32, _, _, value)) = term.cast() {
            return Some(Some(value));
        }
        match term.direct_literal()?.written_bits() {
            (MachineIntegerType::Int64, value)
                if (0..=u32::MAX as i64).contains(&constant_i64(value)) =>
            {
                Some(None)
            }
            _ => None,
        }
    }

    pub fn widened_unsigned_sum_bound_premises(
        &self,
        condition: crate::kernel::BooleanOperandView<'_>,
    ) -> Option<Vec<Proposition>> {
        use crate::kernel::machine_integer::{Relation, comparison::comparison_field_view};
        let query = comparison_field_view(condition, true)?;
        if query.format != MachineIntegerType::Int64 || query.relation != Relation::LessEqual {
            return None;
        }
        let (MachineIntegerType::Int64, MachineBinaryOp::Add, [a, b]) =
            query.operands[0].operand_view().binary()?
        else {
            return None;
        };
        let operands = [
            Self::widened_unsigned_operand_view(a)?,
            Self::widened_unsigned_operand_view(b)?,
        ];
        let mut premises = Vec::new();
        for operand in operands.into_iter().flatten() {
            self.widened_unsigned_interval(operand, |term, unsigned| {
                let sources = self
                    .checked_order_bounds
                    .interval_sources_view(term, unsigned);
                premises.extend(sources.into_iter().flatten());
            });
        }
        Some(premises)
    }

    pub fn decide_widened_sum_bound(
        &self,
        condition: crate::kernel::BooleanOperandView<'_>,
    ) -> Option<bool> {
        use crate::kernel::machine_integer::{Relation, comparison::comparison_field_view};
        let query = comparison_field_view(condition, true)?;
        if query.format != MachineIntegerType::Int64 || query.relation != Relation::LessEqual {
            return None;
        }
        let (MachineIntegerType::Int64, MachineBinaryOp::Add, [a, b]) =
            query.operands[0].operand_view().binary()?
        else {
            return None;
        };
        let a_operand = Self::widened_unsigned_operand_view(a)?;
        let b_operand = Self::widened_unsigned_operand_view(b)?;
        let bound = query.operands[1].operand_view().int64_constant()?;
        let interval = |term: MachineOperandView<'_>, operand: Option<MachineOperandView<'_>>| {
            if let Some(operand) = operand {
                self.widened_unsigned_interval(operand, |_, _| {})
            } else {
                let value = term.int64_constant().expect("checked widened constant");
                (value, value)
            }
        };
        let (a_lo, a_hi) = interval(a, a_operand);
        let (b_lo, b_hi) = interval(b, b_operand);
        if a_hi + b_hi <= bound {
            Some(true)
        } else if a_lo + b_lo > bound {
            Some(false)
        } else {
            None
        }
    }

    /// Whether `x <= x + y` or `y <= x + y` over `uint64`, because the
    /// recorded constant upper bounds of `x` and `y` keep the sum from
    /// wrapping. The two lengths of adjacent held ranges carry such bounds,
    /// so the range the two join into can be split at their meeting point.
    /// One keyed lookup per summand; no chain and no scan.
    pub(super) fn decide_summand_at_most_unsigned_sum(
        &self,
        condition: crate::kernel::BooleanOperandView<'_>,
    ) -> bool {
        use crate::kernel::machine_integer::{Relation, comparison::comparison_field_view};
        let Some(query) = comparison_field_view(condition, true) else {
            return false;
        };
        if query.format != MachineIntegerType::UInt64 || query.relation != Relation::LessEqual {
            return false;
        }
        let summand = query.operands[0].operand_view();
        let Some((MachineIntegerType::UInt64, MachineBinaryOp::Add, [a, b])) =
            query.operands[1].operand_view().binary()
        else {
            return false;
        };
        if !summand.same_predicate_operand(a) && !summand.same_predicate_operand(b) {
            return false;
        }
        let upper = |term: MachineOperandView<'_>| {
            term.uint64_constant()
                .or_else(|| self.indexed_unsigned_wide_upper_bound_view(term))
        };
        upper(a)
            .zip(upper(b))
            .is_some_and(|(a, b)| a.checked_add(b).is_some())
    }

    pub(super) fn int64_interval_view(&self, term: MachineOperandView<'_>) -> Option<(i64, i64)> {
        if let Some(bits) = self.wide_constant_from_equalities_view(term) {
            let value = bits as i64;
            return Some((value, value));
        }
        let (mut lower, mut upper) = term.int64_width_interval().unwrap_or((i64::MIN, i64::MAX));
        for (direct_lower, direct_upper) in self.checked_order_bounds.signed_wide_intervals(term) {
            lower = lower.max(direct_lower);
            upper = upper.min(direct_upper);
        }
        (lower <= upper && (lower != i64::MIN || upper != i64::MAX)).then_some((lower, upper))
    }

    /// The exact facts that bound the `width` term `term` by a constant: the
    /// order facts of that width indexed under `term` itself and its
    /// recorded constant equalities, each returned as the condition fact the
    /// context holds so a certificate can cite it. These are keyed lookups on
    /// `term` only; each indexed bound costs a bounded number of exact fact
    /// lookups. `int32` and `int64` share this selection and differ only in
    /// the order index read and the comparison constructors.
    pub fn signed_constant_bound_facts<'a>(
        &self,
        width: SignedDefinedWidth,
        term: impl Into<MachineOperandView<'a>>,
    ) -> Vec<Proposition> {
        use crate::kernel::proof::arithmetic_special::exact_signed_equality_constant;
        let term = term.into();
        let mut facts = Vec::new();
        let index = match width {
            SignedDefinedWidth::Int32 => &self.signed_order_bounds,
            SignedDefinedWidth::Int64 => &self.int64_signed_order_bounds,
        };
        if let Some(bounds) = index.get_operand(term) {
            use crate::kernel::assumptions::checked_scalar_facts::ScalarOperandKey as Key;
            let format = match width {
                SignedDefinedWidth::Int32 => MachineIntegerType::Int32,
                SignedDefinedWidth::Int64 => MachineIntegerType::Int64,
            };
            let queried = Key::for_format(format, term);
            for (endpoint, other, _, _, source) in bounds.sourced_operands() {
                crate::instrumentation::record_deterministic_work(1);
                let constant = match width {
                    SignedDefinedWidth::Int32 => other.word32_constant().is_some(),
                    SignedDefinedWidth::Int64 => other.int64_constant().is_some(),
                };
                if constant && Key::for_format(format, endpoint) == queried {
                    facts.push(source.clone());
                }
            }
        }
        if let Some(equalities) = self.equality_graph.exact_literal_sources(term) {
            crate::instrumentation::record_deterministic_work(equalities.len().max(1));
            for condition in equalities.keys() {
                let fact = Proposition::condition_is(condition.clone(), true);
                if exact_signed_equality_constant(width, &fact, term).is_some() {
                    facts.push(fact);
                }
            }
        }
        facts
    }

    /// Decide a signed comparison from the two sides' intervals, when one of
    /// them is a pure conditional.
    ///
    /// The gate is deliberate. A conditional has no order facts of its own --
    /// nothing writes `0 <= if c { 1 } else { 0 }` down -- so the indexed
    /// routes an ordinary comparison uses cannot reach it, while its arms are
    /// written terms whose hull is immediate. An ordinary comparison returns
    /// here before any interval is reconstructed, so this adds no work to the
    /// comparisons that already had an answer.
    pub(super) fn decide_signed_order_from_conditional_interval_views(
        &self,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
        strict: bool,
    ) -> Option<bool> {
        if left.conditional_view().is_none() && right.conditional_view().is_none() {
            return None;
        }
        let (left_lower, left_upper) = self.signed_interval_view(left)?;
        let (right_lower, right_upper) = self.signed_interval_view(right)?;
        if strict {
            if left_upper < right_lower {
                return Some(true);
            }
            if left_lower >= right_upper {
                return Some(false);
            }
        } else {
            if left_upper <= right_lower {
                return Some(true);
            }
            if left_lower > right_upper {
                return Some(false);
            }
        }
        None
    }

    /// Returns a conservative signed range for `term`'s 32-bit value. Unknown
    /// endpoints use the full int32 range, so callers can still prove
    /// identities such as `x + 0`. A compound term with no recorded bounds of
    /// its own is ranged from its operands only when that evaluation is known
    /// not to overflow ([`Self::signed_interval_from_operands_view`]); this makes
    /// nested bounds safe to reuse.
    ///
    /// A range is a range of the *value*, and a bound recorded on a compound
    /// term bounds its wrapped value: `0 <= (a - b) <= 10` holds of the
    /// wrapped difference of `INT_MIN` and `INT_MAX - 4`. So a range here is
    /// never evidence that the term's own operation does not overflow; that
    /// question is [`Self::signed_interval_from_operands_view`].
    pub(in crate::kernel) fn signed_interval_view(
        &self,
        term: MachineOperandView<'_>,
    ) -> Option<(i64, i64)> {
        // A shared operand is a DAG entry point even when no outer decision
        // established a scope. Nested queries reuse this borrowed context id.
        let _scope = PureFactContextIdScope::enter(self);
        let key = ambient_assumptions_memo_id(self).map(|id| (id, term.root().clone()));
        if let Some(hit) = key
            .as_ref()
            .and_then(|key| SIGNED_INTERVAL_MEMO.with(|memo| memo.borrow().get(key).copied()))
        {
            return hit;
        }
        let epoch = INCOMPLETE_REASONING_EPOCH.with(Cell::get);
        let result = self.signed_interval_uncached(term);
        if let Some(key) = key
            && (result.is_some() || INCOMPLETE_REASONING_EPOCH.with(Cell::get) == epoch)
        {
            SIGNED_INTERVAL_MEMO.with(|memo| {
                let mut memo = memo.borrow_mut();
                if memo.len() >= SIGNED_INTERVAL_MEMO_LIMIT {
                    memo.clear();
                }
                memo.insert(key, result);
            });
        }
        result
    }

    /// [`Self::signed_interval`] with each endpoint moved past the values an
    /// exact fact says `term` is not: `0 <= x <= 3` with `x != 1`, `x != 2`
    /// and `x != 3` is `[0, 0]`. Maintained contiguous runs skip any number
    /// of written exclusions in one lookup; inferred endpoint exclusions get
    /// one fixed inference per end, without following another chain.
    pub(in crate::kernel) fn signed_interval_past_exclusions_view(
        &self,
        term: MachineOperandView<'_>,
    ) -> Option<(i64, i64)> {
        let (lower, upper) = self.signed_interval_view(term)?;
        let (mut lower, mut upper) = self
            .checked_scalar_facts
            .past_exclusions(term, lower, upper);
        let excluded = |value: i64| {
            crate::instrumentation::record_deterministic_work(1);
            self.has_condition_fact(
                match term {
                    MachineOperandView::Shared(_) => {
                        crate::kernel::IntegerComparisonOperator::Equal.condition(
                            IntegerTerm::Machine(term.retain(MachineIntegerType::Int32)),
                            IntegerTerm::constant(value.into()),
                        )
                    }
                },
                false,
            )
        };
        if lower < upper && excluded(lower) {
            lower += 1;
        }
        if lower < upper && excluded(upper) {
            upper -= 1;
        }
        Some((lower, upper))
    }

    /// The interval is reconstructed over the term's structure, so the walk
    /// is finite with no depth cut: each arithmetic node ranges its operands.
    fn signed_interval_uncached(&self, term: MachineOperandView<'_>) -> Option<(i64, i64)> {
        use crate::kernel::{MachineBinaryOp as Op, MachineCastSpelling as E};
        if let Some(value) = self.signed_constant_known_equal_view(term) {
            return Some((value, value));
        }
        let (mut lower, mut upper) = self
            .equality_graph
            .signed_int32_interval(term)
            .unwrap_or((i64::from(i32::MIN), i64::from(i32::MAX)));
        if lower != i64::from(i32::MIN) && upper != i64::from(i32::MAX) {
            return Some((lower, upper));
        }
        if let Some((lo, hi)) = self.checked_order_bounds.interval_with_strict_view(term) {
            lower = lower.max(lo);
            upper = upper.min(hi);
        }
        if lower != i64::from(i32::MIN) && upper != i64::from(i32::MAX) {
            return (lower <= upper).then_some((lower, upper));
        }
        if let Some((format, op, [left, right])) = term.binary()
            && format.bits() == 32
        {
            if matches!(op, Op::Add | Op::Subtract | Op::Multiply) {
                return self.signed_interval_from_operands_view(term);
            }
            if op == Op::BitwiseAnd
                && let Some(mask) = [left, right]
                    .into_iter()
                    .filter_map(|operand| operand.word32_constant().map(|v| i64::from(v as i32)))
                    .filter(|mask| *mask >= 0)
                    .min()
            {
                let (lo, hi) = (lower.max(0), upper.min(mask));
                return (lo <= hi).then_some((lo, hi));
            }
        }
        if let Some((E::Generic, source, destination, operand)) = term.cast() {
            if source == MachineIntegerType::UInt8 && destination == MachineIntegerType::Int8 {
                let (lo, hi) = self
                    .signed_interval_view(operand)
                    .map(|(lo, hi)| (lo.max(0), hi.min(255)))
                    .unwrap_or((0, 255));
                let (lo, hi) = if hi <= 127 {
                    (lo, hi)
                } else if lo >= 128 {
                    (lo - 256, hi - 256)
                } else {
                    (-128, 127)
                };
                return (lo <= hi).then_some((lo, hi));
            }
            if crate::kernel::primitives::is_narrow_widening32(source, destination) {
                let (min, max) = source.bounds();
                let (lo, hi) = (
                    lower.max(i64::try_from(min).expect("narrow bound")),
                    upper.min(i64::try_from(max).expect("narrow bound")),
                );
                return (lo <= hi).then_some((lo, hi));
            }
            if let Some((lo, hi)) = self.narrowed_cast_interval_view(term) {
                let (lo, hi) = (lower.max(lo), upper.min(hi));
                return (lo <= hi).then_some((lo, hi));
            }
        }
        if let Some((_, [left, right])) = term.conditional_view() {
            let (a, b) = self.signed_interval_view(left)?;
            let (c, d) = self.signed_interval_view(right)?;
            return Some((a.min(c), b.max(d)));
        }
        if term
            .written_read_parts()
            .is_some_and(|(_, _, kind)| kind.is_word32())
            && let Some(resolved) = self.resolve_memory_load_operand(term)
            && let Some((lo, hi)) = self
                .checked_order_bounds
                .interval_with_strict_view(resolved.operand())
        {
            lower = lower.max(lo);
            upper = upper.min(hi);
        }
        (lower <= upper).then_some((lower, upper))
    }

    /// The range of a 32-bit addition, subtraction or multiplication computed
    /// over the integers from its operands' ranges, when every value in it is
    /// an int32; `None` for any other term or when the computed range leaves
    /// int32. Where this answers, the operation does not overflow for any
    /// operand values the facts admit, so its wrapped value is the integer
    /// one and lies in the range. Unlike [`Self::signed_interval`], it never
    /// reads bounds recorded on `term` itself, which bound only the wrapped
    /// value, so this is the question an overflow decision asks.
    pub(in crate::kernel) fn signed_interval_from_operands_view(
        &self,
        term: MachineOperandView<'_>,
    ) -> Option<(i64, i64)> {
        let (lower, upper) = self.integer_interval_from_operands(term)?;
        (i128::from(i32::MIN) <= lower && upper <= i128::from(i32::MAX))
            .then_some((lower as i64, upper as i64))
    }

    /// The integer range of an addition, subtraction or multiplication of
    /// two 32-bit words, from the operands' signed value ranges, with
    /// nothing wrapped. `None` for any other term or an operand with no range.
    fn integer_interval_from_operands(&self, term: MachineOperandView<'_>) -> Option<(i128, i128)> {
        use crate::kernel::MachineBinaryOp as Op;
        let (format, op, [left, right]) = term.binary()?;
        if format.bits() != 32 || !matches!(op, Op::Add | Op::Subtract | Op::Multiply) {
            return None;
        }
        let (a, b) = self.signed_interval_view(left)?;
        let (c, d) = self.signed_interval_view(right)?;
        let (a, b, c, d) = (i128::from(a), i128::from(b), i128::from(c), i128::from(d));
        Some(match op {
            Op::Add => (a + c, b + d),
            Op::Subtract => (a - d, b - c),
            Op::Multiply => {
                let values = [a * c, a * d, b * c, b * d];
                (*values.iter().min()?, *values.iter().max()?)
            }
            _ => unreachable!(),
        })
    }
}

/// Shared term and condition constructors for the tests below.
#[cfg(test)]
mod test_terms {
    use super::*;
    use crate::kernel::{KernelType, MachineBinaryOp};

    pub(super) fn var(id: u64) -> KernelTerm {
        var_at(MachineIntegerType::Int32, id)
    }

    pub(super) fn var64(id: u64) -> KernelTerm {
        var_at(MachineIntegerType::Int64, id)
    }

    pub(super) fn var_at(format: MachineIntegerType, id: u64) -> KernelTerm {
        KernelTerm::variable(KernelType::Program(format.program_type()), Variable(id))
    }

    pub(super) fn int(value: i32) -> KernelTerm {
        int32_word(value)
    }

    pub(super) fn word64(value: i64) -> KernelTerm {
        KernelTerm::machine_word(MachineIntegerType::Int64, u128::from(value as u64))
    }

    pub(super) fn binary(op: MachineBinaryOp, left: &KernelTerm, right: &KernelTerm) -> KernelTerm {
        KernelTerm::machine_binary_shared(
            MachineIntegerType::Int32,
            op,
            [left.clone(), right.clone()],
        )
    }

    pub(super) fn add(left: &KernelTerm, right: &KernelTerm) -> KernelTerm {
        binary(MachineBinaryOp::Add, left, right)
    }

    /// A signed `int32` comparison of two shared operands.
    pub(super) fn compare(
        relation: CompareRelation,
        left: &KernelTerm,
        right: &KernelTerm,
    ) -> StoredConditionTerm {
        StoredConditionTerm::word32_compare_views(
            MachineIntegerType::Int32,
            relation,
            [
                MachineOperandView::Shared(left),
                MachineOperandView::Shared(right),
            ],
        )
    }

    /// A signed `int64` comparison of two shared operands.
    pub(super) fn compare64(
        relation: CompareRelation,
        left: &KernelTerm,
        right: &KernelTerm,
    ) -> StoredConditionTerm {
        let operands = [
            MachineOperandView::Shared(left),
            MachineOperandView::Shared(right),
        ];
        if relation == CompareRelation::Equal {
            return StoredConditionTerm::word64_equal_views(operands);
        }
        StoredConditionTerm::signed_word64_order_views(relation, operands[0], operands[1])
    }

    pub(super) fn overflows(
        format: MachineIntegerType,
        op: OverflowOperation,
        left: &KernelTerm,
        right: &KernelTerm,
    ) -> StoredConditionTerm {
        StoredConditionTerm::machine_overflows_views(
            format,
            op,
            [
                MachineOperandView::Shared(left),
                MachineOperandView::Shared(right),
            ],
        )
    }
}

#[cfg(test)]
mod tests {
    use super::test_terms::*;
    use super::*;
    use CompareRelation as R;
    use OverflowOperation as O;

    #[test]
    fn shared_left_shift_counts_preserve_zero_and_word_boundaries() {
        use crate::kernel::{MachineBinaryOp, MachineOperandView as V};
        let _session = crate::kernel::VerificationSession::enter();
        let facts = PureFactContext::new();
        let x = var(994711);
        let one = int(1);
        let sum = binary(MachineBinaryOp::Add, &one, &one);
        for (left, right, expected) in [
            (int(0), x.clone(), Some(false)),
            (x.clone(), int(0), Some(false)),
            (one.clone(), sum, Some(false)),
            (one.clone(), int(32), None),
            (one, int(-1), None),
        ] {
            assert_eq!(
                facts.decide_left_shift_overflow([V::Shared(&left), V::Shared(&right)]),
                expected
            );
        }
    }

    #[test]
    fn shared_signed_ranges_preserve_wrapping_and_cast_rules() {
        use crate::kernel::{MachineBinaryOp, SharedMachineIntegerTerm};
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let x = var(994701);
        let facts = PureFactContext::new()
            .assume_condition_field(compare(R::LessEqual, &int(2), &x), true)
            .assume_condition_field(compare(R::LessEqual, &x, &int(4)), true);
        for (op, expected) in [
            (MachineBinaryOp::Add, (4, 8)),
            // The word equality graph now retains x - x = 0.
            (MachineBinaryOp::Subtract, (0, 0)),
            (MachineBinaryOp::Multiply, (4, 16)),
            (MachineBinaryOp::BitwiseAnd, (0, 7)),
        ] {
            let right = if op == MachineBinaryOp::BitwiseAnd {
                int(7)
            } else {
                x.clone()
            };
            let root = binary(op, &x, &right);
            let operand = SharedMachineIntegerTerm::from_shared(ty, root).unwrap();
            assert_eq!(
                facts.signed_interval_view(operand.operand_view()),
                Some(expected)
            );
            assert!(!operand.has_boxed_operand());
            if op == MachineBinaryOp::Subtract {
                // Operand-only overflow ranges still ignore correlation.
                assert_eq!(
                    facts.signed_interval_from_operands_view(operand.operand_view()),
                    Some((-2, 2))
                );
            }
        }
        for (source, destination, expected) in [
            (MachineIntegerType::UInt8, MachineIntegerType::Int8, (2, 4)),
            (
                MachineIntegerType::UInt8,
                MachineIntegerType::Int32,
                (0, 255),
            ),
            (MachineIntegerType::Int32, MachineIntegerType::UInt8, (2, 4)),
        ] {
            let root = KernelTerm::machine_cast_shared(
                MachineCastSpelling::Generic,
                source,
                destination,
                var_at(source, 994701),
            );
            assert_eq!(
                facts.signed_interval_view(MachineOperandView::Shared(&root)),
                Some(expected)
            );
        }
        let operand = SharedMachineIntegerTerm::from_shared(ty, add(&x, &int(1))).unwrap();
        let wrapped = PureFactContext::new()
            .assume_condition_field(compare(R::Equal, &x, &int(i32::MAX)), true)
            .assume_condition_field(
                crate::kernel::IntegerComparisonOperator::Equal.condition(
                    IntegerTerm::Machine(operand.clone()),
                    IntegerTerm::constant(i32::MIN.into()),
                ),
                true,
            );
        assert_eq!(
            wrapped.signed_interval_view(operand.operand_view()),
            Some((i64::from(i32::MIN), i64::from(i32::MIN)))
        );
        assert_eq!(
            wrapped.signed_interval_from_operands_view(operand.operand_view()),
            None
        );
        assert!(!operand.has_boxed_operand());
    }

    #[test]
    fn unsigned_spellings_of_signed_division_endpoints_leave_the_overflow_pair_possible() {
        use MachineOperandView::Shared;
        let context = PureFactContext::new();
        let variable = var(95203);
        let unsigned =
            |value: u32| KernelTerm::machine_word(MachineIntegerType::UInt32, u128::from(value));
        for (left, right, expected) in [
            (variable.clone(), unsigned(u32::MAX), None),
            (unsigned(i32::MIN as u32), variable.clone(), None),
            (variable.clone(), unsigned(u32::MAX - 1), Some(false)),
            (unsigned(i32::MIN as u32 + 1), variable, Some(false)),
        ] {
            assert_eq!(
                context.decide_division_overflow(
                    MachineIntegerType::Int32,
                    [Shared(&left), Shared(&right)],
                ),
                expected
            );
        }
    }

    #[test]
    fn int32_division_overflow_is_decided_from_operand_intervals_and_disequalities() {
        let x = var(95_201);
        let y = var(95_202);
        let constant = |value: i32| int((value as u32) as i32);
        let divide = overflows(MachineIntegerType::Int32, O::Divide, &x, &y);
        assert_eq!(
            PureFactContext::new().decide_boolean_operand(divide.producer_view()),
            None
        );
        // `y != 0` alone leaves `INT_MIN / -1` open.
        let nonzero = PureFactContext::new()
            .assume_condition_field(compare(R::Equal, &y, &constant(0)), false);
        assert_eq!(nonzero.decide_boolean_operand(divide.producer_view()), None);
        // A divisor range without `-1`, on either side of it.
        let positive = nonzero
            .clone()
            .assume_condition_field(compare(R::GreaterThan, &y, &constant(0)), true);
        assert_eq!(
            positive.decide_boolean_operand(divide.producer_view()),
            Some(false)
        );
        let below = PureFactContext::new()
            .assume_condition_field(compare(R::LessThan, &y, &constant(-1)), true);
        assert_eq!(
            below.decide_boolean_operand(divide.producer_view()),
            Some(false)
        );
        // A dividend range without `INT_MIN`.
        let nonnegative = nonzero
            .clone()
            .assume_condition_field(compare(R::GreaterEqual, &x, &constant(0)), true);
        assert_eq!(
            nonnegative.decide_boolean_operand(divide.producer_view()),
            Some(false)
        );
        // A disequality on either operand's one overflowing value.
        let not_minus_one = nonzero
            .clone()
            .assume_condition_field(compare(R::Equal, &y, &constant(-1)), false);
        assert_eq!(
            not_minus_one.decide_boolean_operand(divide.producer_view()),
            Some(false)
        );
        let not_int_min = nonzero
            .clone()
            .assume_condition_field(compare(R::Equal, &x, &constant(i32::MIN)), false);
        assert_eq!(
            not_int_min.decide_boolean_operand(divide.producer_view()),
            Some(false)
        );
        // The exact exclusion as one disjunction, in either arm order.
        let dividend_differs =
            Proposition::condition_is(compare(R::Equal, &x, &constant(i32::MIN)), false);
        let divisor_differs =
            Proposition::condition_is(compare(R::Equal, &y, &constant(-1)), false);
        let either = nonzero.clone().assume_proposition(Proposition::Or(
            Box::new(dividend_differs.clone()),
            Box::new(divisor_differs.clone()),
        ));
        assert_eq!(
            either.decide_boolean_operand(divide.producer_view()),
            Some(false)
        );
        let (format, OverflowOperation::Divide, operands) =
            divide.operand_view().overflow().unwrap()
        else {
            panic!("expected a stored division guard");
        };
        assert_eq!(
            either.decide_division_overflow(format, operands),
            Some(false)
        );
        assert_eq!(nonzero.decide_division_overflow(format, operands), None);
        let either_reversed = nonzero.clone().assume_proposition(Proposition::Or(
            Box::new(divisor_differs),
            Box::new(dividend_differs),
        ));
        assert_eq!(
            either_reversed.decide_boolean_operand(divide.producer_view()),
            Some(false)
        );
        // A bound that keeps `-1`, or a disequality elsewhere, leaves it open.
        let wide = nonzero
            .clone()
            .assume_condition_field(compare(R::LessEqual, &y, &constant(5)), true);
        assert_eq!(wide.decide_boolean_operand(divide.producer_view()), None);
        let other_value =
            nonzero.assume_condition_field(compare(R::Equal, &x, &constant(7)), false);
        assert_eq!(
            other_value.decide_boolean_operand(divide.producer_view()),
            None
        );
        // The overflowing pair itself is never decided defined.
        let exceptional = PureFactContext::new()
            .assume_condition_field(compare(R::Equal, &x, &constant(i32::MIN)), true)
            .assume_condition_field(compare(R::Equal, &y, &constant(-1)), true);
        assert_ne!(
            exceptional.decide_boolean_operand(divide.producer_view()),
            Some(false)
        );
    }

    #[test]
    fn int32_negation_overflow_is_excluded_by_a_disequality_at_int_min() {
        let x = var(95_301);
        let constant = |value: i32| int((value as u32) as i32);
        // Unary minus lowers to `0 - x`.
        let negate = overflows(MachineIntegerType::Int32, O::Subtract, &constant(0), &x);
        assert_eq!(
            PureFactContext::new().decide_boolean_operand(negate.producer_view()),
            None
        );
        let excluded = PureFactContext::new()
            .assume_condition_field(compare(R::Equal, &x, &constant(i32::MIN)), false);
        assert_eq!(
            excluded.decide_boolean_operand(negate.producer_view()),
            Some(false)
        );
        let above = PureFactContext::new()
            .assume_condition_field(compare(R::GreaterThan, &x, &constant(i32::MIN)), true);
        assert_eq!(
            above.decide_boolean_operand(negate.producer_view()),
            Some(false)
        );
        // Excluding another value leaves `INT_MIN` open.
        let other_value = PureFactContext::new()
            .assume_condition_field(compare(R::Equal, &x, &constant(0)), false);
        assert_eq!(
            other_value.decide_boolean_operand(negate.producer_view()),
            None
        );
        // The exclusion moves the operand's range by one, no further.
        assert_eq!(
            excluded.decide_boolean_operand(
                overflows(MachineIntegerType::Int32, O::Subtract, &x, &constant(1)).producer_view()
            ),
            Some(false)
        );
        assert_eq!(
            excluded.decide_boolean_operand(
                overflows(MachineIntegerType::Int32, O::Subtract, &x, &constant(2)).producer_view()
            ),
            None
        );
    }

    #[test]
    fn equal_value_intervals_intersect_and_stay_branch_local() {
        let x = var(190_001);
        let y = var(190_002);
        let parent = PureFactContext::new()
            .assume_condition_field(compare(R::GreaterEqual, &x, &int(0)), true)
            .assume_condition_field(compare(R::LessEqual, &y, &int(10)), true);
        let branch = parent
            .clone()
            .assume_condition_field(compare(R::Equal, &x, &y), true);
        assert_eq!(
            branch.signed_interval_view(MachineOperandView::Shared(&x)),
            Some((0, 10))
        );
        assert_eq!(
            branch.signed_interval_view(MachineOperandView::Shared(&y)),
            Some((0, 10))
        );
        assert_eq!(
            parent.signed_interval_view(MachineOperandView::Shared(&x)),
            Some((0, i64::from(i32::MAX)))
        );
        assert_eq!(
            parent.signed_interval_view(MachineOperandView::Shared(&y)),
            Some((i64::from(i32::MIN), 10))
        );
        let impossible = branch.assume_condition_field(compare(R::Equal, &x, &y), false);
        assert!(impossible.is_inconsistent());
        assert_eq!(
            impossible.signed_interval_view(MachineOperandView::Shared(&x)),
            Some((0, 10))
        );
        assert_eq!(
            impossible.signed_interval_view(MachineOperandView::Shared(&y)),
            Some((0, 10))
        );
        let sibling = parent.assume_condition_field(compare(R::Equal, &x, &y), false);
        assert!(!sibling.is_inconsistent());
        assert_eq!(
            sibling.signed_interval_view(MachineOperandView::Shared(&x)),
            Some((0, i64::from(i32::MAX)))
        );
        assert_eq!(
            sibling.signed_interval_view(MachineOperandView::Shared(&y)),
            Some((i64::from(i32::MIN), 10))
        );
    }

    #[test]
    fn equal_value_intervals_preserve_signed_order_and_width() {
        let x = var(190_011);
        let y = var(190_012);
        for (condition, value, expected) in [
            (
                compare(R::LessThan, &x, &int(10)),
                true,
                (i64::from(i32::MIN), 9),
            ),
            (
                compare(R::LessThan, &x, &int(10)),
                false,
                (10, i64::from(i32::MAX)),
            ),
            (
                compare(R::LessEqual, &x, &int(10)),
                false,
                (11, i64::from(i32::MAX)),
            ),
            (
                compare(R::GreaterThan, &x, &int(10)),
                true,
                (11, i64::from(i32::MAX)),
            ),
            (
                compare(R::GreaterEqual, &x, &int(10)),
                false,
                (i64::from(i32::MIN), 9),
            ),
        ] {
            let facts = PureFactContext::new()
                .assume_condition_field(condition, value)
                .assume_condition_field(compare(R::Equal, &x, &y), true);
            assert_eq!(
                facts.signed_interval_view(MachineOperandView::Shared(&y)),
                Some(expected)
            );
        }
        // Int64 facts about the same variables never range them as int32.
        let (x64, y64) = (var64(190_011), var64(190_012));
        let wide = PureFactContext::new()
            .assume_condition_field(compare64(R::GreaterEqual, &x64, &word64(0)), true)
            .assume_condition_field(compare64(R::LessEqual, &x64, &word64(10)), true)
            .assume_condition_field(compare64(R::Equal, &x64, &y64), true);
        assert_eq!(
            wide.signed_interval_view(MachineOperandView::Shared(&y)),
            Some((i64::from(i32::MIN), i64::from(i32::MAX)))
        );
    }

    #[test]
    fn exact_signed_bounds_avoid_context_scan() {
        let x = var(91_001);
        let y = var(91_002);
        let mut assumptions = PureFactContext::new();
        for index in 0..128 {
            let unrelated = var(92_000 + index);
            assumptions = assumptions
                .assume_condition_field(compare(R::LessEqual, &unrelated, &int(1_000)), true);
        }
        for term in [x.clone(), y.clone()] {
            assumptions = assumptions
                .assume_condition_field(compare(R::GreaterEqual, &term, &int(0)), true)
                .assume_condition_field(compare(R::LessEqual, &term, &int(1_000)), true);
        }

        PureFactContext::reset_signed_interval_fallback_fact_visits();
        assert_eq!(
            assumptions.decide_boolean_operand(
                overflows(MachineIntegerType::Int32, O::Add, &x, &y).producer_view()
            ),
            Some(false)
        );
        assert_eq!(PureFactContext::signed_interval_fallback_fact_visits(), 0);
    }

    /// Interval checking requires the intermediate endpoint bound explicitly;
    /// it does not reconstruct a bound by walking symbolic order facts.
    #[test]
    fn an_order_chain_requires_an_explicit_increment_bound() {
        let i = var(96_001);
        let j = var(96_002);
        let lower_and_link = PureFactContext::new()
            .assume_condition_field(compare(R::LessEqual, &int(0), &i), true)
            .assume_condition_field(compare(R::LessEqual, &i, &j), true);
        let bounded = lower_and_link
            .clone()
            .assume_condition_field(compare(R::LessThan, &j, &int(1000)), true);
        let increment = overflows(MachineIntegerType::Int32, O::Add, &i, &int(1));
        assert_eq!(
            bounded.signed_interval_view(MachineOperandView::Shared(&i)),
            Some((0, i64::from(i32::MAX)))
        );
        let bounded = bounded.assume_condition_field(compare(R::LessThan, &i, &int(1000)), true);
        assert_eq!(
            bounded.decide_boolean_operand(increment.producer_view()),
            Some(false)
        );
        assert_eq!(
            bounded.signed_interval_view(MachineOperandView::Shared(&i)),
            Some((0, 999))
        );
        assert_eq!(
            bounded.decide_boolean_operand(
                overflows(MachineIntegerType::Int32, O::Subtract, &i, &int(1)).producer_view()
            ),
            Some(false)
        );
        // `j` unbounded: `i` may be INT32_MAX.
        assert_eq!(
            lower_and_link.decide_boolean_operand(increment.producer_view()),
            None
        );
        // A chain ending at a constant that leaves no room is no bound.
        let at_max = lower_and_link.clone().assume_condition_field(
            compare(R::LessEqual, &j, &int((i32::MAX as u32) as i32)),
            true,
        );
        assert_eq!(
            at_max.decide_boolean_operand(increment.producer_view()),
            None
        );
        // The lower direction: `-5 < k <= i`, `i <= 10` ranges `k - 1`.
        let k = var(96_003);
        let below = PureFactContext::new()
            .assume_condition_field(
                compare(R::LessThan, &int(((-5i32) as u32) as i32), &k),
                true,
            )
            .assume_condition_field(compare(R::LessEqual, &k, &i), true)
            .assume_condition_field(compare(R::LessEqual, &i, &int(10)), true);
        assert_eq!(
            below.signed_interval_view(MachineOperandView::Shared(&k)),
            Some((-4, i64::from(i32::MAX)))
        );
        let below = below.assume_condition_field(compare(R::LessEqual, &k, &int(10)), true);
        assert_eq!(
            below.signed_interval_view(MachineOperandView::Shared(&k)),
            Some((-4, 10))
        );
        // A lower chain needs a constant below: `m <= k` alone leaves `m`
        // at INT32_MIN possible.
        let m = var(96_004);
        let unbounded_below = below.assume_condition_field(compare(R::LessEqual, &m, &k), true);
        assert_eq!(
            unbounded_below.decide_boolean_operand(
                overflows(MachineIntegerType::Int32, O::Subtract, &m, &int(1)).producer_view()
            ),
            None
        );
    }

    #[test]
    fn bounded_nested_increment_uses_reconstructed_interval() {
        let x = var(93_001);
        let once = add(&x, &int(1));
        let assumptions = PureFactContext::new()
            .assume_condition_field(compare(R::GreaterEqual, &x, &int(0)), true)
            .assume_condition_field(compare(R::LessEqual, &x, &int(2147483645)), true);

        assert_eq!(
            assumptions.decide_boolean_operand(
                overflows(MachineIntegerType::Int32, O::Add, &once, &int(1)).producer_view()
            ),
            Some(false)
        );
    }

    #[test]
    fn compound_add_bounds_are_used_before_reconstruction() {
        let x = var(93_003);
        let compound = add(&x, &int(1));
        let assumptions = PureFactContext::new()
            .assume_condition_field(compare(R::GreaterEqual, &compound, &int(0)), true)
            .assume_condition_field(compare(R::LessEqual, &compound, &int(2147483645)), true);

        assert_eq!(
            assumptions.decide_boolean_operand(
                overflows(MachineIntegerType::Int32, O::Add, &compound, &int(2)).producer_view()
            ),
            Some(false)
        );
    }

    #[test]
    fn insufficient_nested_increment_bound_does_not_rule_out_overflow() {
        let x = var(93_002);
        let once = add(&x, &int(1));
        let assumptions = PureFactContext::new()
            .assume_condition_field(compare(R::GreaterEqual, &x, &int(0)), true)
            .assume_condition_field(compare(R::LessEqual, &x, &int(2147483646)), true);

        assert_ne!(
            assumptions.decide_boolean_operand(
                overflows(MachineIntegerType::Int32, O::Add, &once, &int(1)).producer_view()
            ),
            Some(false)
        );
    }

    #[test]
    fn bounded_multiplication_uses_operand_intervals() {
        let x = var(93_004);
        let y = var(93_005);
        let assumptions = PureFactContext::new()
            .assume_condition_field(compare(R::GreaterEqual, &x, &int(0)), true)
            .assume_condition_field(compare(R::LessEqual, &x, &int(100)), true)
            .assume_condition_field(compare(R::GreaterEqual, &y, &int(0)), true)
            .assume_condition_field(compare(R::LessEqual, &y, &int(100)), true);

        assert_eq!(
            assumptions.decide_boolean_operand(
                overflows(
                    MachineIntegerType::Int32,
                    O::Multiply,
                    &var(93_004),
                    &var(93_005)
                )
                .producer_view()
            ),
            Some(false)
        );
    }

    /// Bounds recorded on `a - b` or `a * b` bound the wrapped value of that
    /// term, so they never decide that the operation itself does not
    /// overflow: `INT_MIN - (INT_MAX - 4)` wraps to `5` and `65536 * 65536`
    /// to `0`. The value is still ranged by them. Bounded operands still
    /// decide it (`bounded_multiplication_uses_operand_intervals`).
    #[test]
    fn bounds_on_a_wrapped_result_do_not_rule_out_its_overflow() {
        let a = var(93_010);
        let b = var(93_011);
        use crate::kernel::MachineBinaryOp;
        for (operation, result) in [
            (O::Subtract, binary(MachineBinaryOp::Subtract, &a, &b)),
            (O::Multiply, binary(MachineBinaryOp::Multiply, &a, &b)),
        ] {
            let assumptions = PureFactContext::new()
                .assume_condition_field(compare(R::GreaterEqual, &result, &int(0)), true)
                .assume_condition_field(compare(R::LessEqual, &result, &int(10)), true);
            let overflows = overflows(MachineIntegerType::Int32, operation, &a, &b);
            assert_ne!(
                assumptions.decide_boolean_operand(overflows.producer_view()),
                Some(false),
                "{result:?}"
            );
            assert_eq!(
                assumptions.signed_interval_view(MachineOperandView::Shared(&result)),
                Some((0, 10))
            );
        }
    }

    fn conditional(
        condition: StoredConditionTerm,
        then: KernelTerm,
        otherwise: KernelTerm,
    ) -> KernelTerm {
        KernelTerm::machine_if_shared(
            MachineIntegerType::Int32,
            [condition.kernel_operand(), then, otherwise],
        )
    }

    fn indicator(variable: u64) -> KernelTerm {
        conditional(compare(R::Equal, &var(variable), &int(0)), int(1), int(0))
    }

    #[test]
    fn conditional_interval_checks_keep_unbounded_call_inputs_cold() {
        use crate::kernel::{KernelTermExport, KernelType, ProgramType, VerificationSession};
        let _session = VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let call = KernelTerm::fixture_call(
            KernelType::Program(ProgramType::Int32),
            "unbounded_value".into(),
            vec![var(93_032)],
        );
        let other = indicator(93_033);
        let exports = KernelTermExport::machine_export_count();
        for (left, right) in [(&call, &other), (&other, &call)] {
            assert_eq!(
                assumptions.decide_signed_order_from_conditional_interval_views(
                    MachineOperandView::Shared(left),
                    MachineOperandView::Shared(right),
                    true,
                ),
                None
            );
        }
        assert_eq!(
            assumptions.signed_interval_view(MachineOperandView::Shared(&call)),
            Some((i64::from(i32::MIN), i64::from(i32::MAX)))
        );
        assert!(!call.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn a_conditional_is_ranged_by_the_hull_of_its_arms() {
        let assumptions = PureFactContext::new();
        let indicator = indicator(93_006);

        // Both hull bounds are decided, with the condition left undecided.
        assert_eq!(
            assumptions
                .decide_boolean_operand(compare(R::LessEqual, &int(0), &indicator).producer_view()),
            Some(true)
        );
        assert_eq!(
            assumptions
                .decide_boolean_operand(compare(R::LessEqual, &indicator, &int(1)).producer_view()),
            Some(true)
        );
        assert_eq!(
            assumptions.decide_boolean_operand(
                compare(R::GreaterEqual, &indicator, &int(0)).producer_view()
            ),
            Some(true)
        );
        assert_eq!(
            assumptions
                .decide_boolean_operand(compare(R::LessThan, &indicator, &int(2)).producer_view()),
            Some(true)
        );

        // A bound that only one arm satisfies stays undecided, and one that
        // neither arm satisfies is decided false.
        assert_eq!(
            assumptions
                .decide_boolean_operand(compare(R::LessEqual, &indicator, &int(0)).producer_view()),
            None
        );
        assert_eq!(
            assumptions
                .decide_boolean_operand(compare(R::LessThan, &int(1), &indicator).producer_view()),
            Some(false)
        );
    }

    #[test]
    fn a_conditional_over_bounded_variables_uses_their_intervals() {
        let x = var(93_007);
        let assumptions = PureFactContext::new()
            .assume_condition_field(compare(R::GreaterEqual, &x, &int(3)), true)
            .assume_condition_field(compare(R::LessEqual, &x, &int(9)), true);
        let root = conditional(compare(R::Equal, &x, &int(5)), x, int(4));
        let conditional = root.clone();

        assert_eq!(
            assumptions.decide_boolean_operand(
                compare(R::LessEqual, &int(3), &conditional).producer_view()
            ),
            Some(true)
        );
        assert_eq!(
            assumptions.decide_boolean_operand(
                compare(R::LessEqual, &conditional, &int(9)).producer_view()
            ),
            Some(true)
        );
        assert_eq!(
            assumptions.decide_boolean_operand(
                compare(R::LessEqual, &conditional, &int(8)).producer_view()
            ),
            None
        );
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        assert_eq!(
            assumptions.signed_interval_view(MachineOperandView::Shared(&root)),
            Some((3, 9))
        );
        for (limit, expected) in [(9, Some(true)), (8, None), (2, Some(false))] {
            let condition = crate::kernel::machine_integer::comparison::condition_for_operand_views(
                MachineIntegerType::Int32,
                CompareRelation::LessEqual,
                [
                    MachineOperandView::Shared(&root),
                    MachineOperandView::Shared(&int(limit)),
                ],
            );
            assert_eq!(
                assumptions.decide_boolean_operand(condition.producer_view()),
                expected
            );
        }
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
    }

    #[test]
    fn widened_32_bit_operands_cannot_overflow_int64_addition() {
        use MachineCastSpelling as E;
        use MachineIntegerType::{Int32, Int64, UInt32};
        let facts = PureFactContext::new();
        let t = KernelTerm::machine_cast_shared(
            E::Int64FromUInt32,
            UInt32,
            Int64,
            var_at(UInt32, 94_001),
        );
        let x =
            KernelTerm::machine_cast_shared(E::Int64From32, Int32, Int64, var_at(Int32, 94_002));
        let wide = var64(94_003);
        let decide = |op, left: &KernelTerm, right: &KernelTerm| {
            facts.decide_boolean_operand(overflows(Int64, op, left, right).producer_view())
        };

        // The widenings alone range both operands.
        assert_eq!(decide(O::Add, &t, &x), Some(false));
        assert_eq!(decide(O::Subtract, &t, &x), Some(false));
        assert_eq!(decide(O::Subtract, &x, &t), Some(false));
        // A width range does not fit next to a constant at the int64 edge.
        let max = word64(i64::MAX);
        assert_eq!(decide(O::Add, &t, &max), None);
        assert_eq!(decide(O::Add, &x, &max), None);
        // An int64 atom has no width range of its own.
        assert_eq!(decide(O::Add, &wide, &t), None);
    }

    #[test]
    fn int64_division_and_multiplication_guards_use_only_queried_bounds() {
        let n = var64(95_101);
        let d = var64(95_102);
        let constant = word64;
        let positive = PureFactContext::new()
            .assume_condition_field(compare64(R::GreaterThan, &d, &constant(0)), true);
        let divide = overflows(MachineIntegerType::Int64, O::Divide, &n, &d);
        assert_eq!(
            positive.decide_boolean_operand(divide.producer_view()),
            Some(false)
        );
        assert_eq!(
            positive.decide_boolean_operand(compare64(R::Equal, &d, &constant(0)).producer_view()),
            Some(false)
        );
        assert_eq!(
            PureFactContext::new().decide_boolean_operand(divide.producer_view()),
            None
        );
        let exact = PureFactContext::new()
            .assume_condition_field(compare64(R::Equal, &n, &constant(7)), true)
            .assume_condition_field(compare64(R::Equal, &d, &constant(3)), true);
        assert_eq!(
            exact.decide_boolean_operand(divide.producer_view()),
            Some(false)
        );
        let exceptional = PureFactContext::new()
            .assume_condition_field(compare64(R::Equal, &n, &constant(i64::MIN)), true)
            .assume_condition_field(compare64(R::Equal, &d, &constant(-1)), true);
        assert_ne!(
            exceptional.decide_boolean_operand(divide.producer_view()),
            Some(false)
        );
        assert_ne!(
            PureFactContext::new()
                .assume_condition_field(compare64(R::Equal, &d, &constant(0)), true)
                .decide_boolean_operand(divide.producer_view()),
            Some(false)
        );
        let multiply = overflows(MachineIntegerType::Int64, O::Multiply, &constant(2), &n);
        let bounded = PureFactContext::new()
            .assume_condition_field(compare64(R::LessEqual, &constant(i64::MIN / 2), &n), true)
            .assume_condition_field(compare64(R::LessEqual, &n, &constant(i64::MAX / 2)), true);
        assert_eq!(
            bounded.decide_boolean_operand(multiply.producer_view()),
            Some(false)
        );
        assert_eq!(
            PureFactContext::new().decide_boolean_operand(multiply.producer_view()),
            None
        );
        let same = overflows(MachineIntegerType::Int64, O::Subtract, &n, &n);
        assert_eq!(
            PureFactContext::new().decide_boolean_operand(same.producer_view()),
            Some(false)
        );
    }

    #[test]
    fn int64_constant_division_and_remainder_are_partial_without_panicking() {
        use crate::kernel::MachineBinaryOp;
        let fold = |op, n: i64, d: i64| {
            KernelTerm::literal_machine_binary(
                MachineIntegerType::Int64,
                op,
                &word64(n),
                &word64(d),
            )
            .and_then(|term| MachineOperandView::Shared(&term).written_literal_bits())
            .map(|(_, bits)| bits as u64 as i64)
        };
        for (n, d, quotient, remainder) in [
            (7, 3, Some(2), Some(1)),
            (-7, 3, Some(-2), Some(-1)),
            (i64::MIN, -1, None, None),
            (7, 0, None, None),
        ] {
            assert_eq!(fold(MachineBinaryOp::Divide, n, d), quotient);
            assert_eq!(fold(MachineBinaryOp::Remainder, n, d), remainder);
        }
    }

    #[test]
    fn int64_order_bounds_decide_addition_and_subtraction_overflow() {
        let a = var64(95_001);
        let b = var64(95_002);
        let constant = word64;
        let half = 1i64 << 62;
        let bounded = |a_lower: i64, a_upper: i64, b_lower: i64, b_upper: i64| {
            PureFactContext::new()
                .assume_condition_field(compare64(R::LessEqual, &constant(a_lower), &a), true)
                .assume_condition_field(compare64(R::LessEqual, &a, &constant(a_upper)), true)
                .assume_condition_field(compare64(R::LessEqual, &constant(b_lower), &b), true)
                .assume_condition_field(compare64(R::LessEqual, &b, &constant(b_upper)), true)
        };
        let add = overflows(MachineIntegerType::Int64, O::Add, &a, &b);
        let subtract = overflows(MachineIntegerType::Int64, O::Subtract, &a, &b);

        assert_eq!(
            bounded(0, 1000, 0, 1000).decide_boolean_operand(add.producer_view()),
            Some(false)
        );
        // The exact int64 edge still fits; one past it does not.
        assert_eq!(
            bounded(-half, half - 1, -half, half).decide_boolean_operand(subtract.producer_view()),
            Some(false)
        );
        assert_eq!(
            bounded(-half, half, -half, half).decide_boolean_operand(subtract.producer_view()),
            None
        );
        assert_eq!(
            bounded(0, half, 0, half).decide_boolean_operand(add.producer_view()),
            None
        );
        assert_eq!(
            bounded(0, half - 1, 0, half).decide_boolean_operand(add.producer_view()),
            Some(false)
        );

        // Upper bounds alone leave a negative overflow reachable.
        let upper_only = PureFactContext::new()
            .assume_condition_field(compare64(R::LessEqual, &a, &constant(1000)), true)
            .assume_condition_field(compare64(R::LessEqual, &b, &constant(1000)), true);
        assert_eq!(upper_only.decide_boolean_operand(add.producer_view()), None);

        // A false strict order is the reversed non-strict order: `!(a < 0)`
        // is `0 <= a`, and `!(1000 < a)` is `a <= 1000`.
        let negated = PureFactContext::new()
            .assume_condition_field(compare64(R::LessThan, &a, &constant(0)), false)
            .assume_condition_field(compare64(R::LessThan, &constant(1000), &a), false)
            .assume_condition_field(compare64(R::GreaterEqual, &b, &constant(0)), true)
            .assume_condition_field(compare64(R::GreaterThan, &constant(1001), &b), true);
        assert_eq!(
            negated.decide_boolean_operand(add.producer_view()),
            Some(false)
        );

        // Int32 order facts about the same variables never bound them as int64.
        let (a32, b32) = (var(95_001), var(95_002));
        let int32_bounded = PureFactContext::new()
            .assume_condition_field(compare(R::LessEqual, &int(0), &a32), true)
            .assume_condition_field(compare(R::LessEqual, &a32, &int(1000)), true)
            .assume_condition_field(compare(R::LessEqual, &int(0), &b32), true)
            .assume_condition_field(compare(R::LessEqual, &b32, &int(1000)), true);
        assert_eq!(
            int32_bounded.decide_boolean_operand(add.producer_view()),
            None
        );
    }

    /// The verdict a masked comparison has from ranges alone: a constant
    /// is its own range, and `x & mask` with a nonnegative mask is in
    /// `[0, mask]`.
    fn masked_order_reference(
        relation: CompareRelation,
        mask: u32,
        bound: u32,
        masked_on_left: bool,
    ) -> Option<bool> {
        let masked = (mask <= i32::MAX as u32).then_some((0, i64::from(mask)))?;
        let constant = (i64::from(bound as i32), i64::from(bound as i32));
        let (left, right) = if masked_on_left {
            (masked, constant)
        } else {
            (constant, masked)
        };
        let ((llo, lhi), (rlo, rhi), strict) = match relation {
            CompareRelation::LessThan => (left, right, true),
            CompareRelation::LessEqual => (left, right, false),
            CompareRelation::GreaterThan => (right, left, true),
            CompareRelation::GreaterEqual => (right, left, false),
            CompareRelation::Equal => return None,
        };
        if if strict { lhi < rlo } else { lhi <= rlo } {
            Some(true)
        } else if if strict { llo >= rhi } else { llo > rhi } {
            Some(false)
        } else {
            None
        }
    }

    #[test]
    fn masked_comparison_views_preserve_written_verdicts() {
        use crate::kernel::MachineBinaryOp;
        let context = PureFactContext::new();
        let x = var(985301);
        for mask in [0, 127, i32::MAX as u32, u32::MAX] {
            let masked = binary(MachineBinaryOp::BitwiseAnd, &x, &int(mask as i32));
            for bound in [0, 42, 128, u32::MAX] {
                let constant = int(bound as i32);
                for relation in [
                    CompareRelation::LessThan,
                    CompareRelation::LessEqual,
                    CompareRelation::GreaterThan,
                    CompareRelation::GreaterEqual,
                    CompareRelation::Equal,
                ] {
                    for masked_on_left in [true, false] {
                        let (left, right) = if masked_on_left {
                            (&masked, &constant)
                        } else {
                            (&constant, &masked)
                        };
                        let query = StoredConditionTerm::written_machine_comparison(
                            MachineIntegerType::Int32,
                            relation,
                            [
                                MachineOperandView::Shared(left),
                                MachineOperandView::Shared(right),
                            ],
                        );
                        assert_eq!(
                            context.decide_masked_order(query.producer_view()),
                            masked_order_reference(relation, mask, bound, masked_on_left),
                            "{mask} {bound} {relation:?} {masked_on_left}"
                        );
                    }
                }
            }
        }
    }

    #[cfg(test)]
    mod scaling_tests {
        include!(
            "../../../scaling_tests/kernel/assumptions/condition_reasoning/overflow_intervals/tests.rs"
        );
    }
}

#[cfg(test)]
mod shared_widened_query_tests {
    use super::test_terms::*;
    use super::*;
    use MachineIntegerType::{Int32, Int64, UInt8, UInt32};

    fn uint32_compare(
        relation: CompareRelation,
        term: &KernelTerm,
        bound: u32,
    ) -> StoredConditionTerm {
        let bound = KernelTerm::machine_word(UInt32, u128::from(bound));
        StoredConditionTerm::word32_compare_views(
            UInt32,
            relation,
            [
                MachineOperandView::Shared(term),
                MachineOperandView::Shared(&bound),
            ],
        )
    }

    fn int32_compare(
        relation: CompareRelation,
        term: &KernelTerm,
        bound: i32,
    ) -> StoredConditionTerm {
        StoredConditionTerm::word32_compare_views(
            Int32,
            relation,
            [
                MachineOperandView::Shared(term),
                MachineOperandView::Shared(&int(bound)),
            ],
        )
    }

    fn widen(term: KernelTerm) -> KernelTerm {
        KernelTerm::machine_cast_shared(MachineCastSpelling::Int64FromUInt32, UInt32, Int64, term)
    }

    /// `left + right <= bound` from the operands' ranges alone.
    fn sum_bound(left: (i64, i64), right: (i64, i64), bound: i64) -> Option<bool> {
        if left.1 + right.1 <= bound {
            Some(true)
        } else if left.0 + right.0 > bound {
            Some(false)
        } else {
            None
        }
    }

    #[test]
    fn shared_widened_sum_queries_preserve_bounds_and_sources() {
        use crate::kernel::{IntegerTerm, SharedMachineIntegerTerm};
        use CompareRelation as R;
        let _session = crate::kernel::VerificationSession::enter();
        let a = var_at(UInt32, 986101);
        let b = var_at(UInt32, 986102);
        let full = (0, i64::from(u32::MAX));
        // Each fact set with the ranges it gives `a` and `b`.
        let cases = [
            (vec![], full, full),
            (
                vec![
                    uint32_compare(R::LessEqual, &a, 100),
                    uint32_compare(R::LessEqual, &b, 50),
                ],
                (0, 100),
                (0, 50),
            ),
            (
                vec![
                    int32_compare(R::GreaterEqual, &a, 0),
                    int32_compare(R::LessEqual, &a, 100),
                ],
                (0, 100),
                full,
            ),
            (
                vec![uint32_compare(R::GreaterEqual, &a, u32::MAX - 100)],
                (i64::from(u32::MAX - 100), i64::from(u32::MAX)),
                full,
            ),
        ];
        for (facts, a_range, b_range) in cases {
            let context = facts.iter().fold(PureFactContext::new(), |context, fact| {
                context.assume_condition_field(fact.clone(), true)
            });
            // A byte's widening is in the byte's range, whatever `a`'s facts.
            for (first, first_range) in [
                (a.clone(), a_range),
                (
                    KernelTerm::machine_cast_shared(
                        MachineCastSpelling::Generic,
                        UInt8,
                        UInt32,
                        var_at(UInt8, 986101),
                    ),
                    (0, 255),
                ),
            ] {
                let sum = KernelTerm::machine_binary_shared(
                    Int64,
                    crate::kernel::MachineBinaryOp::Add,
                    [widen(first), widen(b.clone())],
                );
                for bound in [
                    -1,
                    0,
                    49,
                    100,
                    150,
                    i64::from(u32::MAX),
                    2 * i64::from(u32::MAX),
                ] {
                    let expected = sum_bound(first_range, b_range, bound);
                    let written = compare64(R::LessEqual, &sum, &word64(bound));
                    assert_eq!(
                        context.decide_widened_sum_bound(written.producer_view()),
                        expected,
                        "{first_range:?} {b_range:?} {bound}"
                    );
                    let machine =
                        SharedMachineIntegerTerm::from_shared(Int64, sum.clone()).unwrap();
                    let shared = crate::kernel::IntegerComparisonOperator::LessEqual.written(
                        IntegerTerm::Machine(machine.clone()).into(),
                        IntegerTerm::constant(bound.into()).into(),
                    );
                    assert_eq!(
                        context.decide_widened_sum_bound(shared.producer_view()),
                        expected
                    );
                    let selected = context
                        .widened_unsigned_sum_bound_premises(shared.producer_view())
                        .unwrap();
                    assert!(selected.len() <= 12);
                    assert!(selected.iter().all(|p| context.contains_assumed_exact(p)));
                    let selected_context = selected
                        .iter()
                        .fold(PureFactContext::new(), |context, fact| {
                            context.assume_proposition(fact.clone())
                        });
                    assert_eq!(
                        selected_context.decide_widened_sum_bound(shared.producer_view()),
                        expected
                    );
                }
            }
        }
    }
}

#[cfg(test)]
mod shared_overflow_query_tests {
    use super::test_terms::*;
    use super::*;
    use crate::kernel::SharedMachineIntegerTerm;
    use crate::kernel::machine_integer::{Operation, definedness};

    fn query(
        format: MachineIntegerType,
        operation: Operation,
        operand: &SharedMachineIntegerTerm,
        right: IntegerTerm,
    ) -> definedness::OverflowQueryView {
        let exact = operation.exact(IntegerTerm::Machine(operand.clone()), right);
        definedness::overflow_query_of_integer_bound(
            &definedness::ordinary_bounds(format, exact)[0],
            std::iter::once(format),
        )
        .unwrap()
    }

    #[test]
    fn exact_signed_add_overflow_keeps_direct_sources_and_requires_both_bounds() {
        let _session = crate::kernel::VerificationSession::enter();
        use crate::kernel::test_terms::{int32_var, root_condition as conditions};
        let atom = conditions::overflows(
            MachineIntegerType::Int32,
            OverflowOperation::Add,
            &int32_var(Variable(983719)),
            &int32_var(Variable(983720)),
        );
        let parent = PureFactContext::new();
        for truth in [false, true] {
            let fact = Proposition::condition_is(atom.clone(), truth);
            let child = parent.clone().assume_proposition(fact.clone());
            let (answer, sources) = collect_consulted_premises(|| {
                capture_implicit_consulted_premises(|| child.exact_overflow_as_written(&atom))
            });
            assert_eq!(answer, Some(truth));
            assert!(sources.contains(&fact));
        }
        let bounds = definedness::integer_bounds_of_definedness(&Proposition::condition_is(
            atom.clone(),
            false,
        ));
        assert_eq!(bounds.len(), 2);
        let upper = parent.clone().assume_proposition(bounds[0].clone());
        assert_eq!(upper.exact_overflow_as_written(&atom), None);
        let both = upper.assume_proposition(bounds[1].clone());
        let (answer, sources) = collect_consulted_premises(|| {
            capture_implicit_consulted_premises(|| both.exact_overflow_as_written(&atom))
        });
        assert_eq!(answer, Some(false));
        assert!(bounds.iter().all(|bound| sources.contains(bound)));
        assert_eq!(parent.exact_overflow_as_written(&atom), None);
    }

    #[test]
    fn a_built_graph_decides_shared_subtraction_without_exporting_its_operands() {
        use crate::kernel::{KernelTerm, KernelTermExport};
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let operand = binary(MachineBinaryOp::Multiply, &var(983721), &var(983722));
        let condition = StoredConditionTerm::from_root(KernelTerm::boolean_overflow_raw(
            format,
            OverflowOperation::Subtract,
            [operand.clone(), operand],
        ))
        .unwrap();
        let context = PureFactContext::new();
        context.condition_difference_graph();
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            context.decide_boolean_operand(condition.producer_view()),
            Some(false)
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn ordinary_overflow_queries_retain_legacy_sources_and_branch_scope() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let written = add(&var(983717), &var(983718));
        let operand = SharedMachineIntegerTerm::from_shared(format, written.clone()).unwrap();
        let query = query(
            format,
            Operation::Add,
            &operand,
            IntegerTerm::constant(2.into()),
        );
        let source = Proposition::condition_is(
            StoredConditionTerm::written_overflow(
                format,
                OverflowOperation::Add,
                [&written, &int(2)].map(MachineOperandView::Shared),
            ),
            false,
        );
        let parent = PureFactContext::new();
        let child = parent.clone().assume_proposition(source.clone());
        let (answer, sources) = collect_consulted_premises(|| {
            capture_implicit_consulted_premises(|| child.decide_overflow_query(&query))
        });
        assert_eq!(answer, Some(false));
        assert!(sources.contains(&source));
        assert_eq!(parent.decide_overflow_query(&query), None);
        assert!(!operand.has_boxed_operand());
    }

    #[test]
    fn shared_overflow_query_does_not_use_a_wrapped_result_bound() {
        let _session = crate::kernel::VerificationSession::enter();
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        let format = MachineIntegerType::Int32;
        let operand = SharedMachineIntegerTerm::from_shared(format, var(983720)).unwrap();
        let query = query(
            format,
            Operation::Multiply,
            &operand,
            IntegerTerm::constant(2.into()),
        );
        let observed = crate::kernel::machine_integer::representation::operation_observation(
            format,
            Operation::Multiply,
            &operand,
            &SharedMachineIntegerTerm::from_shared(format, int(2)).unwrap(),
        )
        .unwrap();
        let context = PureFactContext::new().assume_condition_field(
            crate::kernel::IntegerComparisonOperator::Equal
                .written(observed.into(), IntegerTerm::constant(6.into()).into()),
            true,
        );
        assert_eq!(context.decide_overflow_query(&query), None);
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
    }

    #[test]
    fn shared_ring_overflow_queries_use_operand_ranges_not_wrapped_results() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [MachineIntegerType::Int32, MachineIntegerType::Int64] {
            let exports = crate::kernel::KernelTermExport::machine_export_count();
            let operand =
                SharedMachineIntegerTerm::from_shared(format, var_at(format, 983719)).unwrap();
            let observe = || IntegerTerm::Machine(operand.clone());
            let parent = PureFactContext::new();
            let bounded = parent
                .clone()
                .assume_condition_field(
                    crate::kernel::IntegerComparisonOperator::LessEqual
                        .condition(observe(), IntegerTerm::constant(10.into())),
                    true,
                )
                .assume_condition_field(
                    crate::kernel::IntegerComparisonOperator::GreaterEqual
                        .condition(observe(), IntegerTerm::constant(0.into())),
                    true,
                );
            for operation in [Operation::Add, Operation::Multiply] {
                let query = query(format, operation, &operand, IntegerTerm::constant(2.into()));
                assert_eq!(bounded.decide_overflow_query(&query), Some(false));
                assert_eq!(parent.decide_overflow_query(&query), None);
            }
            let same = query(format, Operation::Subtract, &operand, observe());
            assert_eq!(parent.decide_overflow_query(&same), Some(false));
            assert_eq!(
                crate::kernel::KernelTermExport::machine_export_count(),
                exports
            );
        }
    }
}

// An opaque retained leaf borrows the same native input used by the existing
// interval rules. Arithmetic parents remain shared and memoized by node id.
