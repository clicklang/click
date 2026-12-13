//! Direct extrema and witnesses for checked order queries. Each admitted fact
//! changes only its two endpoint keys; queries never enumerate those buckets.
use super::*;
use crate::kernel::MachineOperandView;
use crate::kernel::equality_graph::MachineAtom;
use crate::persistent::{PersistentMap, PersistentSet};

type Bound = (i64, StoredConditionTerm, bool);

#[derive(Clone, Debug, Default)]
struct EndpointBounds {
    symbolic_lower: PersistentSet<(StoredConditionTerm, bool)>,
    symbolic_upper: PersistentSet<(StoredConditionTerm, bool)>,
    strict_lower: bool,
    strict_upper: bool,
    lower: PersistentSet<Bound>,
    upper: PersistentSet<Bound>,
}

#[derive(Clone, Debug, Default)]
pub(in crate::kernel) struct CheckedOrderBounds {
    signed_wide: PersistentMap<MachineAtom, EndpointBounds>,
    unsigned_wide_upper:
        PersistentMap<MachineAtom, PersistentSet<(u64, StoredConditionTerm, bool)>>,
    endpoints: [PersistentMap<MachineAtom, EndpointBounds>; 2],
    strict_upper: PersistentMap<MachineAtom, PersistentSet<(StoredConditionTerm, bool)>>,
}

impl CheckedOrderBounds {
    pub(super) fn adjust(&mut self, condition: &StoredConditionTerm, value: bool) {
        if self.adjust_wide(condition, value) {
            return;
        }
        use crate::kernel::machine_integer::{Relation, comparison::comparison_field_view};
        if let Some(view) = comparison_field_view(condition.producer_view(), value) {
            let kind = match view.format {
                MachineIntegerType::Int32 => 0,
                MachineIntegerType::UInt32 => 1,
                _ => return,
            };
            let strict = match view.relation {
                Relation::Less => true,
                Relation::LessEqual => false,
                Relation::Equal | Relation::NotEqual => return,
            };
            self.adjust_word_endpoints(
                kind,
                view.operands[0].operand_view(),
                view.operands[1].operand_view(),
                strict,
                condition,
                value,
            );
        }
    }

    fn word_key(term: MachineOperandView<'_>) -> MachineAtom {
        MachineAtom::from_numeric_operand(MachineIntegerType::Int32, term)
    }

    fn adjust_word_endpoints(
        &mut self,
        kind: usize,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
        strict: bool,
        condition: &StoredConditionTerm,
        value: bool,
    ) {
        if kind == 0 && strict {
            let left = Self::word_key(left);
            let mut sources = self.strict_upper.get(&left).cloned().unwrap_or_default();
            let source = (condition.clone(), value);
            sources = sources.with_value(source);
            self.strict_upper = if sources.is_empty() {
                self.strict_upper.without_key(&left)
            } else {
                self.strict_upper.with_inserted(left.clone(), sources)
            };
        }
        for (endpoint, other, upper) in [(left, right, true), (right, left, false)] {
            let number = other.word32_constant().map(|bits| {
                if kind == 0 {
                    i64::from(bits as i32)
                } else {
                    i64::from(bits)
                }
            });
            let number = number.map(|number| {
                number
                    + if strict {
                        if upper { -1 } else { 1 }
                    } else {
                        0
                    }
            });
            let key = Self::word_key(endpoint);
            let alias = match endpoint {
                MachineOperandView::Shared(_) => None,
                MachineOperandView::Old(term) => {
                    let canonical = crate::kernel::eval::canonical_term(term);
                    (canonical != *term)
                        .then(|| Self::word_key(MachineOperandView::Old(&canonical)))
                }
            };
            for key in std::iter::once(key).chain(alias) {
                crate::instrumentation::record_deterministic_work(1);
                let mut bounds = self.endpoints[kind].get(&key).cloned().unwrap_or_default();
                if number.is_none() {
                    let sources = if upper {
                        &mut bounds.symbolic_upper
                    } else {
                        &mut bounds.symbolic_lower
                    };
                    let source = (condition.clone(), value);
                    *sources = sources.with_value(source);
                }
                if strict {
                    if upper {
                        bounds.strict_upper = true;
                    } else {
                        bounds.strict_lower = true;
                    }
                }
                if let Some(number) = number {
                    let sources = if upper {
                        &mut bounds.upper
                    } else {
                        &mut bounds.lower
                    };
                    let source = (number, condition.clone(), value);
                    *sources = sources.with_value(source);
                }
                self.endpoints[kind] = if bounds.lower.is_empty()
                    && bounds.upper.is_empty()
                    && bounds.symbolic_lower.is_empty()
                    && bounds.symbolic_upper.is_empty()
                    && !bounds.strict_lower
                    && !bounds.strict_upper
                {
                    self.endpoints[kind].without_key(&key)
                } else {
                    self.endpoints[kind].with_inserted(key.clone(), bounds)
                };
            }
        }
    }

    fn adjust_wide(&mut self, condition: &StoredConditionTerm, value: bool) -> bool {
        use crate::kernel::machine_integer::{Relation, comparison::comparison_field_view};
        if let Some(view) = comparison_field_view(condition.producer_view(), value)
            && matches!(
                view.format,
                MachineIntegerType::Int64 | MachineIntegerType::UInt64
            )
        {
            let strict = match view.relation {
                Relation::Less => true,
                Relation::LessEqual => false,
                Relation::Equal | Relation::NotEqual => return true,
            };
            let [left, right] = &view.operands;
            if view.format == MachineIntegerType::UInt64 {
                if let Some(upper) = right.operand_view().uint64_constant()
                    && let Some(upper) = upper.checked_sub(u64::from(strict))
                {
                    let key = MachineAtom::from_numeric_operand(
                        MachineIntegerType::UInt64,
                        left.operand_view(),
                    );
                    crate::instrumentation::record_deterministic_work(1);
                    let sources = self
                        .unsigned_wide_upper
                        .get(&key)
                        .cloned()
                        .unwrap_or_default()
                        .with_value((upper, condition.clone(), value));
                    self.unsigned_wide_upper.insert(key, sources);
                }
                return true;
            }
            for (endpoint, other, upper) in [(left, right, true), (right, left, false)] {
                let Some(number) = other
                    .operand_view()
                    .int64_constant()
                    .and_then(|n| Self::wide_endpoint(n, strict, upper))
                else {
                    continue;
                };
                let key = MachineAtom::from_numeric_operand(
                    MachineIntegerType::UInt64,
                    endpoint.operand_view(),
                );
                self.adjust_wide_endpoint(key, number, upper, condition, value);
                // Shared arithmetic has no atomic load/cast payload to
                // canonicalize; legacy inputs retain their exact alias key.
                if let crate::kernel::MachineOperandView::Old(term) = endpoint.operand_view() {
                    let canonical = crate::kernel::eval::canonical_term(term);
                    if canonical != *term {
                        self.adjust_wide_endpoint(
                            MachineAtom::uint64(canonical),
                            number,
                            upper,
                            condition,
                            value,
                        );
                    }
                }
            }
            return true;
        }
        false
    }

    fn wide_endpoint(number: i64, strict: bool, upper: bool) -> Option<i64> {
        if !strict {
            Some(number)
        } else if upper {
            number.checked_sub(1)
        } else {
            number.checked_add(1)
        }
    }

    fn adjust_wide_endpoint(
        &mut self,
        key: MachineAtom,
        number: i64,
        upper: bool,
        condition: &StoredConditionTerm,
        value: bool,
    ) {
        crate::instrumentation::record_deterministic_work(1);
        let mut bounds = self.signed_wide.get(&key).cloned().unwrap_or_default();
        let sources = if upper {
            &mut bounds.upper
        } else {
            &mut bounds.lower
        };
        let source = (number, condition.clone(), value);
        *sources = sources.with_value(source);
        if bounds.lower.is_empty() && bounds.upper.is_empty() {
            self.signed_wide.remove(&key);
        } else {
            self.signed_wide.insert(key, bounds);
        }
    }

    // TODO(M5-delete): read by scaling_tests/.../checked_order_bounds/tests.rs
    // (D) with a written endpoint; delete when it reads the view form.
    #[cfg(test)]
    pub(super) fn signed_wide_interval(&self, term: &OldMachineTerm) -> Option<(i64, i64)> {
        self.signed_wide_interval_view(crate::kernel::MachineOperandView::Old(term))
    }

    pub(super) fn signed_wide_interval_view(
        &self,
        term: crate::kernel::MachineOperandView<'_>,
    ) -> Option<(i64, i64)> {
        let _checking =
            crate::instrumentation::CheckingWorkScope::new("read indexed signed wide bounds", 1);
        crate::instrumentation::record_deterministic_work(1);
        let key = MachineAtom::from_numeric_operand(MachineIntegerType::UInt64, term);
        let bounds = self.signed_wide.get(&key)?;
        Some((
            bounds
                .lower
                .iter()
                .next_back()
                .map_or(i64::MIN, |bound| bound.0),
            bounds.upper.iter().next().map_or(i64::MAX, |bound| bound.0),
        ))
    }

    pub(super) fn unsigned_wide_upper_view(&self, term: MachineOperandView<'_>) -> Option<u64> {
        if self.unsigned_wide_upper.is_empty() {
            return None;
        }
        crate::instrumentation::record_deterministic_work(1);
        let key = MachineAtom::from_numeric_operand(MachineIntegerType::UInt64, term);
        self.unsigned_wide_upper
            .get(&key)?
            .iter()
            .next()
            .map(|bound| bound.0)
    }

    // TODO(M5-delete): read by condition_reasoning/overflow_intervals.rs (Z)
    // with a canonical written word; delete when it reads `interval_view`.
    pub(super) fn interval(&self, term: &OldMachineTerm, unsigned: bool) -> Option<(i64, i64)> {
        self.interval_view(MachineOperandView::Old(term), unsigned)
    }

    pub(super) fn interval_view(
        &self,
        term: MachineOperandView<'_>,
        unsigned: bool,
    ) -> Option<(i64, i64)> {
        // Intrinsic comparisons have no admitted bounds. Do not start a
        // checking operation or retain an operand for an empty index.
        if self.endpoints[usize::from(unsigned)].is_empty() {
            return None;
        }
        let _checking =
            crate::instrumentation::CheckingWorkScope::new("read indexed order bounds", 1);
        crate::instrumentation::record_deterministic_work(1);
        let bounds = self.endpoints[usize::from(unsigned)].get(&Self::word_key(term))?;
        if bounds.lower.is_empty() && bounds.upper.is_empty() {
            return None;
        }
        let (min, max) = if unsigned {
            (0, i64::from(u32::MAX))
        } else {
            (i64::from(i32::MIN), i64::from(i32::MAX))
        };
        Some((
            bounds
                .lower
                .iter()
                .next_back()
                .map_or(min, |bound| min.max(bound.0)),
            bounds
                .upper
                .iter()
                .next()
                .map_or(max, |bound| max.min(bound.0)),
        ))
    }

    /// The two numeric extrema used by `interval_view`, with their exact
    /// admitted sources. Selection is fixed-size even when one endpoint has
    /// many weaker bounds; it does not enumerate that endpoint's bucket.
    pub(super) fn interval_sources_view(
        &self,
        term: MachineOperandView<'_>,
        unsigned: bool,
    ) -> [Option<Proposition>; 2] {
        let _checking =
            crate::instrumentation::CheckingWorkScope::new("select indexed interval bounds", 1);
        crate::instrumentation::record_deterministic_work(1);
        let Some(bounds) = self.endpoints[usize::from(unsigned)].get(&Self::word_key(term)) else {
            return [None, None];
        };
        let source =
            |(_, condition, value): &Bound| Proposition::condition_is(condition.clone(), *value);
        [
            bounds.lower.iter().next_back().map(source),
            bounds.upper.iter().next().map(source),
        ]
    }

    /// Recover an exact source for an observation query from the already
    /// maintained extrema. No additional admission index or bucket scan.
    pub(super) fn exact_observation_source(
        &self,
        condition: crate::kernel::BooleanOperandView<'_>,
        truth: bool,
    ) -> Option<Proposition> {
        use crate::kernel::machine_integer::{
            Relation, comparison::structural_native_comparison_view,
        };
        let view = structural_native_comparison_view(condition, truth)?;
        let unsigned = match view.format {
            MachineIntegerType::Int32 => false,
            MachineIntegerType::UInt32 => true,
            _ => return None,
        };
        if !matches!(view.relation, Relation::Less | Relation::LessEqual) {
            return None;
        }
        let [left, right] = view
            .operands
            .each_ref()
            .map(|operand| operand.operand_view());
        let (term, upper) = if right.written_literal_bits().is_some() {
            (left, true)
        } else if left.written_literal_bits().is_some() {
            (right, false)
        } else {
            return None;
        };
        let source = self.interval_sources_view(term, unsigned)[usize::from(upper)].clone()?;
        super::observation_comparisons::same_comparison(condition, truth, &source).then_some(source)
    }

    /// Select a single retained signed lower bound with a symbolic operand.
    /// Ambiguous endpoint buckets have no implicit witness.
    pub(in crate::kernel) fn sole_symbolic_signed_lower_bound(
        &self,
        term: MachineOperandView<'_>,
    ) -> Option<crate::kernel::machine_integer::comparison::NativeComparisonView<'_>> {
        crate::instrumentation::record_deterministic_work(1);
        let bounds = self.endpoints[0].get(&Self::word_key(term))?;
        let sources = &bounds.symbolic_lower;
        if sources.len() != 1 {
            return None;
        }
        let (condition, value) = sources.iter().next()?;
        crate::kernel::machine_integer::comparison::comparison_field_view(
            condition.producer_view(),
            *value,
        )
    }

    /// At most one numeric extremum and one unambiguous symbolic source per
    /// direction. The fixed four slots are selected, never a bucket iterator.
    // TODO(M5-delete): called by condition_reasoning/decision.rs (Z) with a
    // written variable; take a view once that caller passes one.
    pub(super) fn constant_evidence_sources(
        &self,
        term: &OldMachineTerm,
    ) -> [Option<Proposition>; 4] {
        let _checking =
            crate::instrumentation::CheckingWorkScope::new("select constant bound evidence", 1);
        crate::instrumentation::record_deterministic_work(1);
        let Some(bounds) = self.endpoints[0].get(&Self::word_key(MachineOperandView::Old(term)))
        else {
            return [None, None, None, None];
        };
        let proposition =
            |(_, condition, value): &Bound| Proposition::condition_is(condition.clone(), *value);
        let singleton = |sources: &PersistentSet<(StoredConditionTerm, bool)>| {
            if sources.len() != 1 {
                return None;
            }
            let (condition, value) = sources.iter().next()?;
            Some(Proposition::condition_is(condition.clone(), *value))
        };
        [
            bounds.lower.iter().next_back().map(proposition),
            bounds.upper.iter().next().map(proposition),
            singleton(&bounds.symbolic_lower),
            singleton(&bounds.symbolic_upper),
        ]
    }

    /// Numeric extrema and carrier limits implied by a direct strict edge.
    pub(super) fn interval_with_strict_view(
        &self,
        term: MachineOperandView<'_>,
    ) -> Option<(i64, i64)> {
        let _checking =
            crate::instrumentation::CheckingWorkScope::new("read direct signed interval", 1);
        crate::instrumentation::record_deterministic_work(1);
        let bounds = self.endpoints[0].get(&Self::word_key(term))?;
        let (lower, upper) = self
            .interval_view(term, false)
            .unwrap_or((i64::from(i32::MIN), i64::from(i32::MAX)));
        Some((
            lower.max(i64::from(i32::MIN) + i64::from(bounds.strict_lower)),
            upper.min(i64::from(i32::MAX) - i64::from(bounds.strict_upper)),
        ))
    }

    pub(super) fn strict_upper_view(&self, term: MachineOperandView<'_>) -> Option<Proposition> {
        let _checking =
            crate::instrumentation::CheckingWorkScope::new("select indexed order witness", 1);
        crate::instrumentation::record_deterministic_work(1);
        let (condition, value) = self
            .strict_upper
            .get(&Self::word_key(term))?
            .iter()
            .next()?;
        Some(Proposition::condition_is(condition.clone(), *value))
    }

    pub(super) fn upper_below_max_view(&self, term: MachineOperandView<'_>) -> Option<Proposition> {
        let _checking =
            crate::instrumentation::CheckingWorkScope::new("select indexed order witness", 1);
        crate::instrumentation::record_deterministic_work(1);
        let (number, condition, value) = self.endpoints[0]
            .get(&Self::word_key(term))?
            .upper
            .iter()
            .next()?;
        (*number < i64::from(i32::MAX))
            .then(|| Proposition::condition_is(condition.clone(), *value))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_bounds_keep_closed_arithmetic_and_signedness() {
        use crate::kernel::{IntegerTerm, SharedMachineIntegerTerm};
        let _session = crate::kernel::VerificationSession::enter();
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
        ] {
            use crate::kernel::assumptions::test_terms::{binary, literal, var_at};
            let x = var_at(format, Variable(982003));
            let bound = binary(
                format,
                MachineBinaryOp::Add,
                literal(format, 1),
                literal(format, 2),
            );
            let observe = |root: &crate::kernel::KernelTerm| {
                SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap()
            };
            let left = observe(&x);
            let right = observe(&bound);
            let condition = crate::kernel::IntegerComparisonOperator::LessEqual.condition(
                IntegerTerm::Machine(left.clone()),
                IntegerTerm::Machine(right.clone()),
            );
            let mut index = CheckedOrderBounds::default();
            index.adjust(&condition, true);
            let read = |index: &CheckedOrderBounds| {
                if format == MachineIntegerType::Int64 {
                    index.signed_wide_interval_view(left.operand_view())
                } else {
                    index.interval_view(left.operand_view(), format == MachineIntegerType::UInt32)
                }
            };
            assert_eq!(read(&index).unwrap().1, 3);
            assert!(!left.has_boxed_operand());
            assert!(!right.has_boxed_operand());
        }
    }

    #[test]
    fn signed_wide_extrema_keep_strictness_and_branches() {
        let _session = crate::kernel::VerificationSession::enter();
        use crate::kernel::assumptions::test_terms::{compare, literal, var_at};
        let x = var_at(MachineIntegerType::Int64, Variable(982000));
        let less = |n: i64| {
            compare(
                MachineIntegerType::Int64,
                crate::kernel::CompareRelation::LessThan,
                x.clone(),
                literal(MachineIntegerType::Int64, n as u64 as u128),
            )
        };
        let mut index = CheckedOrderBounds::default();
        index.adjust(&less(10), true);
        index.adjust(&less(0), false);
        assert_eq!(
            index.signed_wide_interval_view(MachineOperandView::Shared(&x)),
            Some((0, 9))
        );
        let mut branch = index.clone();
        branch.adjust(&less(5), true);
        assert_eq!(
            branch.signed_wide_interval_view(MachineOperandView::Shared(&x)),
            Some((0, 4))
        );
        assert_eq!(
            index.signed_wide_interval_view(MachineOperandView::Shared(&x)),
            Some((0, 9))
        );
        // Preserve the old interval reader's refusal to wrap an impossible
        // strict endpoint. Contradiction handling remains a separate rule.
        let mut impossible = CheckedOrderBounds::default();
        impossible.adjust(&less(i64::MIN), true);
        assert_eq!(
            impossible.signed_wide_interval_view(MachineOperandView::Shared(&x)),
            None
        );
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/kernel/assumptions/checked_order_bounds/tests.rs");
    }
}
