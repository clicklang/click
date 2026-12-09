//! Endpoint-selected equalities and contiguous excluded-value runs.
//! Admission changes only the written endpoints; queries never enumerate facts.
use super::*;
use crate::kernel::execution_value::storage_keys::ScalarStorageKey;
use crate::kernel::integer_exclusions::ExcludedIntegers;
use crate::kernel::machine_integer::{Relation, comparison::comparison_field_view};
use crate::kernel::primitives::WrittenWordSlot;
use crate::kernel::{MachineOperandView, equality_graph::MachineAtom};
use crate::persistent::{PersistentMap, PersistentSet};

/// The neutral key is shared by equal inputs; a reader can still recover this
/// operand's written producer when it requests compatibility output.
#[derive(Clone, Debug)]
pub(in crate::kernel) struct WrittenScalarOperand {
    key: NumericWordKey,
    producer: std::sync::Arc<WrittenWordSlot>,
}

impl WrittenScalarOperand {
    pub(in crate::kernel) fn word(&self) -> &OldMachineTerm {
        self.producer.written()
    }

    pub(in crate::kernel) fn matches(&self, word: &OldMachineTerm) -> bool {
        self.key == NumericWordKey::written(word)
    }
}

impl PartialEq for WrittenScalarOperand {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key
    }
}
impl Eq for WrittenScalarOperand {}
impl PartialOrd for WrittenScalarOperand {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for WrittenScalarOperand {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.key.cmp(&other.key)
    }
}
impl std::hash::Hash for WrittenScalarOperand {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::hash::Hash::hash(&self.key, state);
    }
}

// Arithmetic has shared syntax identities. Opaque legacy leaves must stay in
// this context's index: globally interning a memory load compares states
// from independent verification arenas and charges unrelated memory contents.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(in crate::kernel) enum ScalarOperandKey {
    Shared(MachineAtom),
    Written(WrittenScalarOperand),
}

impl ScalarOperandKey {
    pub(in crate::kernel) fn operand_view(&self) -> MachineOperandView<'_> {
        match self {
            Self::Shared(term) => term.operand_view(),
            Self::Written(term) => match term.producer.as_ref() {
                crate::kernel::WrittenWordSlot::Produced(operand) => operand.operand_view(),
                _ => MachineOperandView::Old(term.word()),
            },
        }
    }

    pub(in crate::kernel) fn written(word: &OldMachineTerm) -> Self {
        Self::Written(WrittenScalarOperand {
            key: NumericWordKey::written(word),
            producer: std::sync::Arc::new(word.clone().into()),
        })
    }

    pub(super) fn numeric_key(&self) -> NumericWordKey {
        match self {
            Self::Shared(operand) => NumericWordKey::Shared(operand.clone()),
            Self::Written(operand) => operand.key.clone(),
        }
    }

    pub(super) fn canonical(ty: MachineIntegerType, view: MachineOperandView<'_>) -> Self {
        use crate::kernel::memory_history::canonicalize_retained_order_arithmetic;

        match view {
            MachineOperandView::Shared(root)
                if (root.has_machine_reads() || root.retains_written_arithmetic_source())
                    && matches!(
                        root.node(),
                        crate::kernel::KernelTermNode::MachineBinary { .. }
                            | crate::kernel::KernelTermNode::MachineUnary { .. }
                    )
                    && crate::kernel::eval::operand_mentions_a_memory_load(view) =>
            {
                if let Some(canonical) = canonicalize_retained_order_arithmetic(root) {
                    return Self::for_format(ty, MachineOperandView::Shared(&canonical));
                }
                let written = root.written_operator().expect("selected arithmetic");
                Self::for_format(
                    ty,
                    MachineOperandView::Old(&crate::kernel::eval::canonical_term(&written)),
                )
            }
            MachineOperandView::Shared(_) => Self::for_format(ty, view),
            MachineOperandView::Old(term) => {
                if matches!(
                    term,
                    OldMachineTerm::RetainedBinary { .. } | OldMachineTerm::RetainedUnary(_)
                ) && crate::kernel::eval::operand_mentions_a_memory_load(view)
                {
                    let root = crate::kernel::KernelTerm::written_machine_operand(ty, term);
                    if let Some(canonical) = canonicalize_retained_order_arithmetic(&root) {
                        return Self::for_format(ty, MachineOperandView::Shared(&canonical));
                    }
                }
                Self::for_format(
                    ty,
                    MachineOperandView::Old(&crate::kernel::eval::canonical_term(term)),
                )
            }
        }
    }

    pub(in crate::kernel) fn new(view: MachineOperandView<'_>) -> Self {
        Self::for_format(MachineIntegerType::Int32, view)
    }

    pub(in crate::kernel) fn for_format(
        ty: MachineIntegerType,
        view: MachineOperandView<'_>,
    ) -> Self {
        Self::project_key(ty, view, Self::Shared, Self::written)
    }

    pub(super) fn project_key<R>(
        ty: MachineIntegerType,
        view: MachineOperandView<'_>,
        shared: impl FnOnce(MachineAtom) -> R,
        written: impl FnOnce(&OldMachineTerm) -> R,
    ) -> R {
        // Both 32-bit literal spellings denote the same word at this format.
        // Normalize only the key's fixed-size literal; retain each fact's
        // original operand and source proposition unchanged.
        let literal = (ty.format().bits() == 32)
            .then(|| view.literal())
            .flatten()
            .filter(|literal| {
                matches!(
                    literal.written_literal_bits(),
                    Some((crate::kernel::MachineIntegerType::UInt32, _))
                )
            })
            .map(OldMachineTerm::constant_word32);
        let view = literal
            .as_ref()
            .map(MachineOperandView::Old)
            .unwrap_or(view);
        match view {
            MachineOperandView::Shared(_) => shared(MachineAtom::from_numeric_operand(ty, view)),
            MachineOperandView::Old(term) => {
                if matches!(term, OldMachineTerm::ClickFunctionApplication { .. }) {
                    // A call retains its typed argument identity regardless
                    // of the producer's native/shared carrier choice.
                    return shared(MachineAtom::from_numeric_operand(ty, view));
                }
                // Leaf imports have fixed work. Retaining them merely changes
                // cold/warm accounting; only compound operands avoid a walk.
                if matches!(
                    term,
                    OldMachineTerm::RetainedVariable(_) | OldMachineTerm::RetainedLiteral(_)
                ) && let Some(root) =
                    crate::kernel::KernelTermImport::default().machine_arithmetic(ty, term)
                {
                    return shared(MachineAtom::from_numeric_operand(
                        ty,
                        MachineOperandView::Shared(&root),
                    ));
                }
                if let Some(import) =
                    crate::kernel::SharedMachineIntegerTerm::import_arithmetic(ty, term)
                {
                    shared(MachineAtom::from_numeric_operand(ty, import.operand_view()))
                } else if selected_call_expression(view) {
                    // Only a cold import needs this selected syntax walk;
                    // retained native imports above keep repeated lookup work.
                    shared(MachineAtom::from_numeric_operand(ty, view))
                } else {
                    written(term)
                }
            }
        }
    }
}

// Inspect only the selected numeric syntax, never call arguments, states,
// or ambient facts. Other opaque leaves keep their existing context-local key.
fn selected_call_expression(root: MachineOperandView<'_>) -> bool {
    let mut pending = vec![root];
    let mut has_call = false;
    while let Some(view) = pending.pop() {
        crate::instrumentation::record_deterministic_work(1);
        if matches!(
            view,
            MachineOperandView::Old(OldMachineTerm::ClickFunctionApplication { .. })
        ) {
            has_call = true;
        } else if view.variable().is_some() || view.written_literal_bits().is_some() {
        } else if let Some((_, _, operands)) = view.binary() {
            pending.extend(operands);
        } else if let Some((_, _, operand)) = view.unary() {
            pending.push(operand);
        } else if let Some((_, _, _, operand)) = view.cast() {
            pending.push(operand);
        } else {
            return false;
        }
    }
    has_call
}

#[derive(Clone, Debug, Default)]
pub(in crate::kernel) struct CheckedScalarFacts {
    literals: PersistentMap<ScalarOperandKey, PersistentSet<(StoredConditionTerm, bool)>>,
    equalities: PersistentMap<(u64, ScalarStorageKey), PersistentSet<StoredConditionTerm>>,
    exclusions: PersistentMap<ScalarOperandKey, ExcludedIntegers>,
}

impl CheckedScalarFacts {
    pub(super) fn adjust(&mut self, condition: &StoredConditionTerm, value: bool) {
        let producer = condition.producer_view();
        if value
            && let Some((
                MachineIntegerType::Int32 | MachineIntegerType::UInt32,
                CompareRelation::Equal,
                endpoints,
            )) = condition
                .operand_view()
                .comparison()
                .or_else(|| producer.comparison())
        {
            for operand in endpoints {
                let key = Self::written_key(operand);
                let sources = self.equalities.get(&key).cloned().unwrap_or_default();
                self.equalities
                    .insert(key, sources.with_value(condition.clone()));
            }
        }
        // A native word equality keeps its typed endpoints; other
        // comparisons use the selected comparison reading.
        let equality = match producer.comparison() {
            Some((
                format @ (MachineIntegerType::Int32 | MachineIntegerType::UInt32),
                CompareRelation::Equal,
                operands,
            )) if super::literal_machine_match_operand(
                format,
                CompareRelation::Equal,
                operands,
            )
            .is_none() =>
            {
                Some(operands)
            }
            _ => None,
        };
        let view;
        let (equal, [left, right]) = if let Some(operands) = equality {
            (value, operands)
        } else {
            let Some(selected) = comparison_field_view(producer, value) else {
                return;
            };
            view = selected;
            if !matches!(
                view.format,
                MachineIntegerType::Int32 | MachineIntegerType::UInt32
            ) {
                return;
            }
            let equal = match view.relation {
                Relation::Equal => true,
                Relation::NotEqual => false,
                _ => return,
            };
            (
                equal,
                view.operands
                    .each_ref()
                    .map(|operand| operand.operand_view()),
            )
        };
        for (endpoint, other) in [(left, right), (right, left)] {
            crate::instrumentation::record_deterministic_work(1);
            let number = other.word32_constant().map(|bits| i64::from(bits as i32));
            if equal && number.is_some() {
                let key = ScalarOperandKey::new(endpoint);
                let sources = self.literals.get(&key).cloned().unwrap_or_default();
                let source = (condition.clone(), value);
                let sources = sources.with_value(source);
                self.literals = if sources.is_empty() {
                    self.literals.without_key(&key)
                } else {
                    self.literals.with_inserted(key.clone(), sources)
                };
            }
            if !equal && let Some(number) = number {
                let key = ScalarOperandKey::new(endpoint);
                let alias = match endpoint {
                    MachineOperandView::Shared(_) => None,
                    MachineOperandView::Old(term) => {
                        let canonical = crate::kernel::eval::canonical_term(term);
                        (canonical != *term)
                            .then(|| ScalarOperandKey::new(MachineOperandView::Old(&canonical)))
                    }
                };
                for key in std::iter::once(key).chain(alias) {
                    let mut excluded = self.exclusions.get(&key).cloned().unwrap_or_default();
                    excluded.insert(i128::from(number));
                    self.exclusions.insert(key, excluded);
                }
            }
        }
    }

    pub(super) fn literal_equality(
        &self,
        term: MachineOperandView<'_>,
    ) -> Option<&(StoredConditionTerm, bool)> {
        let _checking =
            crate::instrumentation::CheckingWorkScope::new("select literal equality", 1);
        crate::instrumentation::record_deterministic_work(1);
        let key = ScalarOperandKey::new(term);
        self.literals.get(&key)?.iter().next()
    }

    fn written_key(term: MachineOperandView<'_>) -> (u64, ScalarStorageKey) {
        let key = match term {
            MachineOperandView::Old(word) => ScalarStorageKey::native(word),
            MachineOperandView::Shared(root) => root.scalar_storage_key(),
        };
        // The index matches exact operands. Order its keys by their retained
        // fingerprints first and compare syntax only on a fingerprint match.
        (key.fingerprint(), key)
    }

    pub(super) fn singleton_equality<'a>(
        &self,
        term: impl Into<MachineOperandView<'a>>,
    ) -> Option<&StoredConditionTerm> {
        let _checking =
            crate::instrumentation::CheckingWorkScope::new("select anchored equality", 1);
        crate::instrumentation::record_deterministic_work(1);
        let sources = self.equalities.get(&Self::written_key(term.into()))?;
        (sources.len() == 1).then(|| sources.iter().next().expect("singleton"))
    }

    pub(super) fn past_exclusions(
        &self,
        term: MachineOperandView<'_>,
        lower: i64,
        upper: i64,
    ) -> (i64, i64) {
        let _checking =
            crate::instrumentation::CheckingWorkScope::new("read excluded interval endpoints", 1);
        crate::instrumentation::record_deterministic_work(1);
        let key = ScalarOperandKey::new(term);
        let Some(excluded) = self.exclusions.get(&key) else {
            return (lower, upper);
        };
        let lower = excluded
            .containing(i128::from(lower))
            .map_or(lower, |(_, end)| (end + 1).min(i128::from(upper)) as i64);
        let upper = excluded
            .containing(i128::from(upper))
            .map_or(upper, |(start, _)| {
                (start - 1).max(i128::from(lower)) as i64
            });
        (lower, upper)
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/assumptions/checked_scalar_facts/tests.rs");
}

#[cfg(test)]
#[test]
fn opaque_scalar_keys_keep_each_written_read_producer() {
    use std::hash::{DefaultHasher, Hash, Hasher};
    for exact_first in [false, true] {
        let _session = crate::kernel::VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let points = [exact_first, !exact_first].map(|exact| {
            if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            }
        });
        let address = Address::symbolic(Variable(993282));
        let keys = points.each_ref().map(|point| {
            let word = OldMachineTerm::read_named(point.clone(), address.clone(), LoadKind::Bits64);
            ScalarOperandKey::written(&word)
        });
        let hash = |key: &ScalarOperandKey| {
            let mut state = DefaultHasher::new();
            key.hash(&mut state);
            state.finish()
        };
        assert!(keys[0].cmp(&keys[1]).is_eq());
        assert_eq!(hash(&keys[0]), hash(&keys[1]));
        for (key, point) in keys.iter().zip(&points).rev() {
            let (seen, _, _) = key
                .operand_view()
                .written_read_point()
                .expect("selected read");
            assert!(seen.written_read_key() == point.written_read_key());
        }
    }
}

#[test]
fn retained_order_arithmetic_keys_match_written_keys_without_export() {
    use crate::kernel::{
        KernelMemoryRead, KernelTerm, KernelTermExport, MachineBinaryOp, ProgramValue,
        RetainedInt32, SymbolicMemory, VerificationSession,
    };
    for (format, value) in [
        (
            MachineIntegerType::Int32,
            ProgramValue::Int32(RetainedInt32::literal(13)),
        ),
        (MachineIntegerType::UInt64, ProgramValue::uint64_literal(29)),
    ] {
        let _session = VerificationSession::enter();
        let kind = LoadKind::of_type(format.program_type()).unwrap();
        let address = SymbolicMemory::global_pointer("resolved-order-key");
        let entry = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block("global:resolved-order-key", 8))
            .begin_function_entry_memory();
        let stored = entry
            .clone()
            .with_memory(entry.memory().clone().store(address.clone(), value));
        let arithmetic = |state: &ExecutionState, address: &Address| {
            let read = KernelMemoryRead::at(state.program_point().for_exact_read(), address)
                .written_read(kind);
            KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [
                    KernelTerm::from_owned_machine_read(format, read),
                    KernelTerm::machine_word(format, 2),
                ],
            )
        };
        let root = arithmetic(&stored, &address);
        let exports = KernelTermExport::machine_export_count();
        let key = ScalarOperandKey::canonical(format, MachineOperandView::Shared(&root));
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        let written = KernelTermExport::condition_machine_operand(&root).unwrap();
        let legacy = |term| {
            let canonical = crate::kernel::eval::canonical_term(term);
            ScalarOperandKey::for_format(format, MachineOperandView::Old(&canonical))
        };
        let expected = legacy(&written);
        assert_eq!(key, expected);
        assert_eq!(
            ScalarOperandKey::canonical(format, MachineOperandView::Old(&written)),
            expected
        );
        assert!(
            key.operand_view()
                .same_predicate_operand(expected.operand_view())
        );

        let unresolved = arithmetic(&entry, &address);
        let project = crate::kernel::memory_history::canonicalize_retained_order_arithmetic;
        assert!(project(&unresolved).is_none());
        let read_point = entry.program_point().for_exact_read();
        if format == MachineIntegerType::Int32 {
            let wider_address = address.offset_by_bytes(8);
            let wider = arithmetic(&entry, &wider_address);
            crate::kernel::eval::record_read_access_width(&read_point, &wider_address, kind, 8);
            assert!(project(&wider).is_none());
        }
        crate::kernel::eval::record_read_access_width(
            &read_point,
            &address,
            kind,
            kind.byte_width(),
        );
        let exports = KernelTermExport::machine_export_count();
        assert!(project(&unresolved).is_some());
        let key = ScalarOperandKey::canonical(format, MachineOperandView::Shared(&unresolved));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let written = KernelTermExport::condition_machine_operand(&unresolved).unwrap();
        assert_eq!(key, legacy(&written));
    }
}
