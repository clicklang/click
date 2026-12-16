//! Endpoint-selected equalities and contiguous excluded-value runs.
//! Admission changes only the written endpoints; queries never enumerate facts.
use super::*;
use crate::kernel::execution_value::storage_keys::ScalarStorageKey;
use crate::kernel::integer_exclusions::ExcludedIntegers;
use crate::kernel::machine_integer::{Relation, comparison::comparison_field_view};
use crate::kernel::{MachineOperandView, equality_graph::MachineAtom};
use crate::persistent::{PersistentMap, PersistentSet};

/// Equality uses the neutral key. Replay follows this operand's producer,
/// including its original read point and declaration metadata.
#[derive(Clone, Debug)]
pub(in crate::kernel) struct WrittenScalarOperand {
    key: NumericWordKey,
    producer: KernelTerm,
}

impl WrittenScalarOperand {
    pub(in crate::kernel) fn matches(&self, operand: MachineOperandView<'_>) -> bool {
        self.key == NumericWordKey::of_view(operand)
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

// Arithmetic uses shared syntax identities. Index opaque numeric keys in
// this context so comparing loads never visits unrelated memory contents.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(in crate::kernel) enum ScalarOperandKey {
    Shared(MachineAtom),
    Written(WrittenScalarOperand),
}

impl ScalarOperandKey {
    pub(in crate::kernel) fn operand_view(&self) -> MachineOperandView<'_> {
        match self {
            Self::Shared(term) => term.operand_view(),
            Self::Written(term) => MachineOperandView::Shared(&term.producer),
        }
    }

    pub(in crate::kernel) fn written(producer: KernelTerm) -> Self {
        Self::Written(WrittenScalarOperand {
            key: NumericWordKey::of_view(MachineOperandView::Shared(&producer)),
            producer,
        })
    }

    pub(super) fn numeric_key(&self) -> NumericWordKey {
        match self {
            Self::Shared(operand) => NumericWordKey::Shared(operand.clone()),
            Self::Written(operand) => operand.key.clone(),
        }
    }

    pub(super) fn canonical(ty: MachineIntegerType, view: MachineOperandView<'_>) -> Self {
        // Shared order endpoints are already selected. Only arithmetic
        // containing reads can change below its top-level operator.
        if let MachineOperandView::Shared(root) = view
            && (!(root.has_machine_reads() || root.retains_written_arithmetic_source())
                || !matches!(
                    root.node(),
                    crate::kernel::KernelTermNode::MachineBinary { .. }
                        | crate::kernel::KernelTermNode::MachineUnary { .. }
                )
                || !crate::kernel::eval::operand_mentions_a_memory_load(view))
        {
            return Self::for_format(ty, view);
        }
        let root = crate::kernel::eval::canonical_machine_operand(ty, view);
        Self::for_format(ty, MachineOperandView::Shared(&root))
    }

    pub(in crate::kernel) fn new(view: MachineOperandView<'_>) -> Self {
        Self::for_format(MachineIntegerType::Int32, view)
    }

    pub(in crate::kernel) fn for_format(
        ty: MachineIntegerType,
        view: MachineOperandView<'_>,
    ) -> Self {
        // Normalize the key only. The fact keeps its own producer and spelling.
        if ty.format().bits() == 32
            && let Some((MachineIntegerType::UInt32, bits)) =
                view.direct_literal().map(|literal| literal.written_bits())
        {
            let word = KernelTerm::comparison_uint32_literal(ty, bits as u32);
            return Self::Shared(MachineAtom::from_numeric_operand(
                ty,
                MachineOperandView::Shared(&word),
            ));
        }
        if let MachineOperandView::Shared(root) = view
            && let Some(slot) = root.node().written_word_slot()
            && slot.is_float_arithmetic()
        {
            // This opaque key must also find facts recorded from an explicitly
            // supplied floating operation, independent of the observation width.
            return Self::written(root.clone());
        }
        let MachineOperandView::Old(term) = view else {
            return Self::Shared(MachineAtom::from_numeric_operand(ty, view));
        };
        // A call retains its argument identity even when the arguments are not
        // arithmetic. Admit other written producers once, before observing them.
        if matches!(term, OldMachineTerm::ClickFunctionApplication { .. }) {
            return Self::Shared(MachineAtom::from_numeric_operand(ty, view));
        }
        if let Some(root) = KernelTermImport::default().machine_arithmetic(ty, term) {
            Self::Shared(MachineAtom::from_numeric_operand(
                ty,
                MachineOperandView::Shared(&root),
            ))
        } else if selected_call_expression(view) {
            Self::Shared(MachineAtom::from_numeric_operand(ty, view))
        } else {
            Self::written(KernelTerm::written_machine_operand(ty, term))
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
                    MachineOperandView::Old(_) => {
                        let canonical =
                            ScalarOperandKey::canonical(MachineIntegerType::Int32, endpoint);
                        (canonical != key).then_some(canonical)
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
            // Exercise the context-local written key as well as its typed producer.
            let read = crate::kernel::WrittenMachineRead::named(
                point.clone(),
                Box::new(address.clone()),
                LoadKind::Bits64,
            );
            ScalarOperandKey::written(KernelTerm::from_owned_machine_read(
                MachineIntegerType::UInt64,
                read,
            ))
        });
        let hash = |key: &ScalarOperandKey| {
            let mut state = DefaultHasher::new();
            key.hash(&mut state);
            state.finish()
        };
        assert!(keys[0].cmp(&keys[1]).is_eq());
        assert_eq!(hash(&keys[0]), hash(&keys[1]));
        for (key, point) in keys.iter().zip(&points).rev() {
            let MachineOperandView::Shared(producer) = key.operand_view() else {
                panic!("reading a scalar key must keep the selected producer");
            };
            let (seen, _, _) = MachineOperandView::Shared(producer)
                .written_read_point()
                .expect("selected read");
            assert!(seen.written_read_key() == point.written_read_key());
        }
    }
}

#[cfg(test)]
#[test]
fn opaque_scalar_match_keys_do_not_request_a_written_result() {
    use crate::kernel::{KernelMatch, WrittenWordSlot, test_terms};
    let _session = crate::kernel::VerificationSession::enter();
    let slot = WrittenWordSlot::fixture_match_arm(
        KernelMatch::test_scrutinee(vec![]),
        "Arm",
        vec![],
        Default::default(),
        test_terms::int32_variable(993_283),
    );
    let root = KernelTerm::from_written_word_slot(MachineIntegerType::Int32, slot);
    let key = ScalarOperandKey::written(root.clone());
    assert!(
        matches!(key.operand_view(), MachineOperandView::Shared(producer) if producer == &root)
    );
    assert!(crate::kernel::eval::written_read_operand(key.operand_view()).is_none());
    assert_eq!(
        key.numeric_key(),
        NumericWordKey::of_view(key.operand_view())
    );
    assert!(!root.written_compound_has_native_output());
}

#[test]
fn order_arithmetic_keys_resolve_stores_and_keep_unresolved_read_widths() {
    use crate::kernel::{
        KernelMemoryRead, KernelTerm, KernelTermExport, MachineBinaryOp, ProgramValue,
        RetainedInt32, SymbolicMemory, VerificationSession,
    };
    for (format, value, bits) in [
        (
            MachineIntegerType::Int32,
            ProgramValue::Int32(RetainedInt32::literal(13)),
            13,
        ),
        (
            MachineIntegerType::UInt64,
            ProgramValue::uint64_literal(29),
            29,
        ),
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
        let check = |root: &KernelTerm, expected: &KernelTerm| {
            let exports = KernelTermExport::machine_export_count();
            let key = ScalarOperandKey::canonical(format, MachineOperandView::Shared(root));
            let expected =
                ScalarOperandKey::for_format(format, MachineOperandView::Shared(expected));
            assert_eq!(key, expected);
            assert!(
                key.operand_view()
                    .same_predicate_operand(expected.operand_view())
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        };
        let resolved = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Add,
            [
                KernelTerm::machine_word(format, bits),
                KernelTerm::machine_word(format, 2),
            ],
        );
        check(&arithmetic(&stored, &address), &resolved);

        let read_point = entry.program_point().for_exact_read();
        let unresolved = arithmetic(&entry, &address);
        let width =
            |address: &Address| crate::kernel::eval::read_access_width(&read_point, address, kind);
        assert_eq!(width(&address), None);
        check(&unresolved, &unresolved);
        if format == MachineIntegerType::Int32 {
            let wider_address = address.offset_by_bytes(8);
            let wider = arithmetic(&entry, &wider_address);
            crate::kernel::eval::record_read_access_width(&read_point, &wider_address, kind, 8);
            check(&wider, &wider);
            assert_eq!(width(&wider_address), Some(8));
        }
        crate::kernel::eval::record_read_access_width(
            &read_point,
            &address,
            kind,
            kind.byte_width(),
        );
        check(&unresolved, &unresolved);
        assert_eq!(width(&address), Some(kind.byte_width()));
    }
}
