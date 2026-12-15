//! Shared endpoints and their original supporting propositions. Readers inspect
//! views; a consumer requiring a written output exports that selected value.
use super::checked_scalar_facts::ScalarOperandKey as Key;
use super::*;
use crate::kernel::machine_integer::{
    Relation,
    comparison::{ComparisonOperand, NativeComparisonView, comparison_field_view},
};
use crate::kernel::{MachineOperandView as V, StoredMachineTerm};
use crate::persistent::{PersistentMap, PersistentSet};

type BoundKey = (Key, Key, bool, bool);
// The numeric edge can name a different written operand in each premise.
type BoundSources = PersistentMap<Proposition, [StoredMachineTerm; 2]>;

pub(super) fn order_view<'a>(
    condition: impl Into<BooleanOperandView<'a>>,
    truth: bool,
) -> Option<NativeComparisonView<'a>> {
    let condition = condition.into();
    let view = comparison_field_view(condition, truth)?;
    let view = if condition.is_integer_comparison() {
        view.widened().unwrap_or(view)
    } else {
        view
    };
    matches!(view.relation, Relation::Less | Relation::LessEqual).then_some(view)
}

#[derive(Clone, Debug, Default)]
pub(in crate::kernel) struct Bounds {
    entries: PersistentMap<BoundKey, BoundSources>,
    // Original true signed <=/< sources, retained separately from normalized
    // reversed/negated edges for the memory-containment premise rule.
    written_signed: PersistentMap<BoundKey, PersistentSet<Proposition>>,
}
impl Bounds {
    pub(in crate::kernel) fn sourced_operands(
        &self,
    ) -> impl Iterator<Item = (V<'_>, V<'_>, bool, bool, &Proposition)> {
        self.entries
            .iter()
            .map(|((_, _, strict, forward), sources)| {
                let (source, [own, other]) = sources.iter().next().expect("bound source");
                (
                    own.operand_view(),
                    other.operand_view(),
                    *strict,
                    *forward,
                    source,
                )
            })
    }
    pub(super) fn written_signed_operands(
        &self,
    ) -> impl Iterator<Item = (V<'_>, V<'_>, bool, bool)> {
        self.written_signed
            .keys()
            .map(|(own, other, strict, forward)| {
                (own.operand_view(), other.operand_view(), *strict, *forward)
            })
    }

    pub(in crate::kernel) fn operand_keys(
        &self,
    ) -> impl Iterator<Item = (V<'_>, V<'_>, bool, bool)> {
        self.entries.keys().map(|(own, other, strict, forward)| {
            (own.operand_view(), other.operand_view(), *strict, *forward)
        })
    }

    /// The stored endpoint keys of each bound, as admission built them. A
    /// walk follows these rather than rebuilding a key from each endpoint's
    /// view, which would re-intern the endpoint's whole term at every edge.
    pub(in crate::kernel) fn stored_keys(&self) -> impl Iterator<Item = (&Key, &Key, bool, bool)> {
        self.entries
            .keys()
            .map(|(own, other, strict, forward)| (own, other, *strict, *forward))
    }
}

#[derive(Clone, Debug, Default)]
pub(in crate::kernel) struct OrderBoundIndex {
    format: Option<MachineIntegerType>,
    endpoints: PersistentMap<Key, Bounds>,
}
impl OrderBoundIndex {
    pub(in crate::kernel) fn get_operand(&self, term: V<'_>) -> Option<&Bounds> {
        self.endpoints.get(&Key::for_format(self.format?, term))
    }
    /// Unlike search_bounds, canonicalize shared arithmetic containing reads too.
    pub(super) fn bound_views<'a>(
        &'a self,
        format: MachineIntegerType,
        term: V<'_>,
    ) -> impl Iterator<Item = (V<'a>, V<'a>, bool, bool)> + use<'a> {
        let direct = self.get_operand(term);
        let key = Key::for_format(format, term);
        let canonical = Key::canonical(format, term);
        let alias = (canonical != key)
            .then(|| self.get_operand(canonical.operand_view()))
            .flatten();
        direct
            .into_iter()
            .chain(alias)
            .flat_map(Bounds::operand_keys)
    }

    /// Search the cited spelling first. A written operand may also name a
    /// selected read indexed by `adjust`. Visit each distinct bucket once.
    pub(super) fn search_bounds(&self, term: V<'_>) -> impl Iterator<Item = &Bounds> {
        self.format.into_iter().flat_map(move |format| {
            let key = Key::for_format(format, term);
            let alias = match term {
                V::Shared(_) => None,
                V::Old(_) => Some(Key::canonical(format, term)).filter(|other| other != &key),
            };
            std::iter::once(key)
                .chain(alias)
                .filter_map(|key| self.endpoints.get(&key))
        })
    }

    /// The bounds filed under a key built for `format`, without rebuilding
    /// it from a view. `None` when this index holds another format.
    pub(in crate::kernel) fn get_key(
        &self,
        format: MachineIntegerType,
        key: &Key,
    ) -> Option<&Bounds> {
        (self.format? == format).then_some(())?;
        self.endpoints.get(key)
    }
    /// Select the original source of exactly this edge, without walking the
    /// endpoint's other bounds or materializing either operand.
    pub(in crate::kernel) fn exact_source(
        &self,
        left: V<'_>,
        right: V<'_>,
        strict: bool,
    ) -> Option<&Proposition> {
        crate::instrumentation::record_deterministic_work(1);
        let format = self.format?;
        let left = Key::for_format(format, left);
        let right = Key::for_format(format, right);
        self.endpoints
            .get(&left)?
            .entries
            .get(&(left, right, strict, true))?
            .keys()
            .next()
    }

    pub(in crate::kernel) fn shares_root_with(&self, other: &Self) -> bool {
        self.format == other.format && self.endpoints.shares_root_with(&other.endpoints)
    }
    pub(super) fn adjust(&mut self, view: &NativeComparisonView<'_>, source: &Proposition) {
        self.format = Some(view.format);
        let [left, right] = view
            .operands
            .each_ref()
            .map(|operand| operand.operand_view());
        let [written_left, written_right] = view.operands.each_ref().map(|operand| {
            if let ComparisonOperand::Observation(observation) = operand
                && let Some(root) = observation.written_root()
            {
                return StoredMachineTerm::from_root(root.clone()).expect("order operand");
            }
            match operand.operand_view() {
                V::Shared(root) => {
                    StoredMachineTerm::from_root(root.clone()).expect("order operand")
                }
                V::Old(word) => StoredMachineTerm::from_written_word(view.format, word.clone()),
            }
        });
        let strict = view.relation == Relation::Less;
        let written_signed = matches!(source, Proposition::ConditionIs(condition, true)
            if crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(condition.producer_view())
                .is_some_and(|view| view.format == MachineIntegerType::Int32 && !view.negated
                    && matches!(view.relation, CompareRelation::LessThan | CompareRelation::LessEqual)));
        for (own, other, forward, written) in [
            (
                left,
                right,
                true,
                [written_left.clone(), written_right.clone()],
            ),
            (right, left, false, [written_right, written_left]),
        ] {
            let key = Key::for_format(view.format, own);
            let canonical = Key::canonical(view.format, own);
            let bound = (
                key.clone(),
                Key::for_format(view.format, other),
                strict,
                forward,
            );
            for endpoint in
                std::iter::once(key.clone()).chain((canonical != key).then_some(canonical))
            {
                let mut bounds = self.endpoints.get(&endpoint).cloned().unwrap_or_default();
                let sources = bounds.entries.get(&bound).cloned().unwrap_or_default();
                let sources = sources.with_inserted(source.clone(), written.clone());
                bounds.entries = bounds.entries.with_inserted(bound.clone(), sources);
                if written_signed {
                    let sources = bounds
                        .written_signed
                        .get(&bound)
                        .cloned()
                        .unwrap_or_default();
                    let sources = sources.with_value(source.clone());
                    bounds.written_signed = if sources.is_empty() {
                        bounds.written_signed.without_key(&bound)
                    } else {
                        bounds.written_signed.with_inserted(bound.clone(), sources)
                    };
                }
                self.endpoints = if bounds.entries.is_empty() {
                    self.endpoints.without_key(&endpoint)
                } else {
                    self.endpoints.with_inserted(endpoint, bounds)
                };
            }
        }
    }
}

#[derive(Clone, Debug, Default)]
pub(in crate::kernel) struct Edges {
    entries: PersistentMap<(Key, bool), ()>,
}
impl Edges {
    pub(in crate::kernel) fn operand_keys(&self) -> impl Iterator<Item = (V<'_>, bool)> {
        self.entries
            .keys()
            .map(|(term, strict)| (term.operand_view(), *strict))
    }
}
#[derive(Clone, Debug, Default)]
pub(in crate::kernel) struct OrderEdgeIndex {
    format: Option<MachineIntegerType>,
    endpoints: PersistentMap<Key, Edges>,
}
impl OrderEdgeIndex {
    pub(in crate::kernel) fn get_operand(&self, term: V<'_>) -> Option<&Edges> {
        self.endpoints.get(&Key::for_format(self.format?, term))
    }
    pub(super) fn adjust(
        &mut self,
        format: MachineIntegerType,
        from: V<'_>,
        to: V<'_>,
        strict: bool,
    ) {
        self.format = Some(format);
        let from = Key::canonical(format, from);
        let edge = (Key::canonical(format, to), strict);
        let mut edges = self.endpoints.get(&from).cloned().unwrap_or_default();
        edges.entries = edges.entries.with_inserted(edge, ());

        self.endpoints = if edges.entries.is_empty() {
            self.endpoints.without_key(&from)
        } else {
            self.endpoints.with_inserted(from, edges)
        };
    }
}

#[cfg(test)]
// TODO(M5-delete): exercises written comparison operands
// (`ComparisonOperand::Written`); a typed read root has no exact/indexed
// spelling to keep apart. Delete with that operand form.
#[test]
fn equal_order_bound_keys_keep_each_branch_admitted_read() {
    for exact_first in [false, true] {
        let _session = crate::kernel::VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let address = Address::symbolic(Variable(9182));
        let format = MachineIntegerType::Int32;
        let right = OldMachineTerm::var(Variable(9183));
        let read = |exact| {
            let selected = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            OldMachineTerm::read_named(selected, address.clone(), LoadKind::Int32)
        };
        let [first, second] = [exact_first, !exact_first].map(read);
        assert_eq!(first, second);
        let source = |left| {
            Proposition::condition_is(
                StoredConditionTerm::written_machine_comparison(
                    format,
                    CompareRelation::LessThan,
                    [V::Old(left), V::Old(&right)],
                ),
                true,
            )
        };
        let [first_source, second_source] = [&first, &second].map(source);
        let adjust = |index: &mut OrderBoundIndex, left, source| {
            index.adjust(
                &NativeComparisonView {
                    format,
                    relation: Relation::Less,
                    operands: [
                        ComparisonOperand::Written(left),
                        ComparisonOperand::Written(&right),
                    ],
                },
                source,
            );
        };
        let mut original = OrderBoundIndex::default();
        adjust(&mut original, &first, &first_source);
        let mut sibling = OrderBoundIndex::default();
        adjust(&mut sibling, &second, &second_source);
        for (index, expected) in [(&sibling, !exact_first), (&original, exact_first)] {
            let bound = index
                .get_operand(V::Old(&second))
                .expect("equal bound endpoint");
            assert!(std::ptr::eq(
                index.search_bounds(V::Old(&second)).next().unwrap(),
                bound
            ));
            let (left, _, strict, forward, premise) =
                bound.sourced_operands().next().expect("admitted bound");
            assert!(strict && forward);
            assert_eq!(
                left.written_read_parts().unwrap().0.is_exact_read(),
                expected
            );
            assert!(std::ptr::eq(
                premise,
                index
                    .exact_source(V::Old(&first), V::Old(&right), true)
                    .unwrap(),
            ));
        }
    }
}
