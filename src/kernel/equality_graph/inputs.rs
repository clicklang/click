//! Persistent admitted equality inputs, distinct from query registrations.
//!
//! A derived resource index may fork its own graph checkpoint and apply only
//! later admitted inputs. It never imports a sibling's query-local node IDs or
//! class unions, and never scans the proof context to recover those inputs.
use super::*;
use crate::kernel::{CompareRelation, MachineIntegerType, StoredMachineTerm};
use std::sync::Arc;

#[derive(Clone)]
pub(super) enum Input {
    Pointer(Pointer, Pointer),
    PointerReadValue(Address, Address),
    Address(Address, Address),
    Offset(AddressOffset, AddressOffset),
    Machine(MachineEquality),
    Algebraic(AlgebraicSide, AlgebraicSide),
    Integer(
        crate::kernel::SharedIntegerTerm,
        crate::kernel::SharedIntegerTerm,
    ),
    CheckedRead(Address, Address),
}

/// One side of an admitted algebraic equality, kept in the form it was
/// asserted in: a lowered root, or a written term.
#[derive(Clone)]
pub(super) enum AlgebraicSide {
    Written(AlgebraicTerm),
    Root(crate::kernel::KernelTerm),
}

impl AlgebraicSide {
    pub(super) fn new(operand: super::AlgebraicOperand<'_>) -> Self {
        match operand {
            super::AlgebraicOperand::Written(term) => Self::Written(term.clone()),
            super::AlgebraicOperand::Root(root) => Self::Root(root.clone()),
        }
    }

    pub(super) fn operand(&self) -> super::AlgebraicOperand<'_> {
        match self {
            Self::Written(term) => super::AlgebraicOperand::Written(term),
            Self::Root(root) => super::AlgebraicOperand::Root(root),
        }
    }
}

/// The selected operands and the written comparison format. Wide scalar
/// classes use 64 bits but their admitted equality premise is spelled Int64.
#[derive(Clone)]
pub(super) struct MachineEquality {
    pub(super) format: MachineIntegerType,
    operands: [StoredMachineTerm; 2],
    /// Exact compound producers whose generic child slots needed different graph coordinates.
    cited: Option<Box<[Option<crate::kernel::KernelTerm>; 2]>>,
    pub(super) may_have_pointer: bool,
}

impl MachineEquality {
    pub(super) fn prepare(
        format: MachineIntegerType,
        operands: [MachineOperandView<'_>; 2],
    ) -> Self {
        // Selecting a read may consult its graph. Do this before locking, and
        // replay the selected inputs directly in a derived checkpoint.
        let mut may_have_pointer = false;
        let mut cited = [None, None];
        let operands = std::array::from_fn(|i| {
            let view = operands[i];
            let input = match view {
                MachineOperandView::Old(word) => Some(word),
                MachineOperandView::Shared(root) if !root.is_shared_machine_operand() => {
                    if let Some(word) = root.written_machine_input() {
                        Some(word)
                    } else {
                        // Prepare a generic slot's selected reads now. A fork
                        // reuses this coordinate and cites the original expression.
                        may_have_pointer = true;
                        let coordinate =
                            super::machine_inputs::graph_root(root, |carrier, word| {
                                let selected =
                                    prepare_machine_equality_input(word, &mut may_have_pointer);
                                crate::kernel::KernelTerm::retained_native_machine_operand(
                                    carrier, &selected,
                                )
                            });
                        cited[i] = Some(root.clone());
                        return StoredMachineTerm::from_root(coordinate)
                            .expect("prepared machine graph operand");
                    }
                }
                MachineOperandView::Shared(_) => None,
            };
            if let Some(word) = input {
                return StoredMachineTerm::from_written_word(
                    format,
                    prepare_machine_equality_input(word, &mut may_have_pointer),
                );
            }
            let MachineOperandView::Shared(root) = view else {
                unreachable!()
            };
            if let Some(read) = retained_comparison_read(root) {
                may_have_pointer = true;
                return StoredMachineTerm::new(format, read);
            }
            if let Some(read) = view
                .variable()
                .and_then(crate::kernel::eval::registered_load_read_for_variable)
            {
                may_have_pointer = true;
                return StoredMachineTerm::new(
                    format,
                    KernelTerm::from_owned_machine_read(format, read),
                );
            }
            may_have_pointer = true;
            StoredMachineTerm::from_root(root.clone()).expect("machine graph operand")
        });
        Self {
            format,
            operands,
            cited: cited.iter().any(Option::is_some).then(|| Box::new(cited)),
            may_have_pointer,
        }
    }

    pub(super) fn views(&self) -> [MachineOperandView<'_>; 2] {
        self.operands
            .each_ref()
            .map(StoredMachineTerm::operand_view)
    }

    fn read_condition(&self) -> Option<StoredConditionTerm> {
        let operands = self.views();
        if !operands.into_iter().any(is_scalar_read) {
            return None;
        }
        let operands = match &self.cited {
            Some(cited) => std::array::from_fn(|i| {
                cited[i]
                    .as_ref()
                    .map(MachineOperandView::Shared)
                    .unwrap_or(operands[i])
            }),
            None => operands,
        };
        Some(match operands {
            [
                MachineOperandView::Old(left),
                MachineOperandView::Old(right),
            ] => StoredConditionTerm::from_written_machine_comparison(
                self.format,
                CompareRelation::Equal,
                [
                    crate::kernel::MachineOperandView::Old(left),
                    crate::kernel::MachineOperandView::Old(right),
                ],
            ),
            _ => StoredConditionTerm::written_machine_comparison_with_raw_reads(
                self.format,
                CompareRelation::Equal,
                operands,
            ),
        })
    }
}

pub(super) struct History {
    depth: usize,
    input: Input,
    parent: Option<Arc<History>>,
}

impl Drop for History {
    fn drop(&mut self) {
        let mut parent = self.parent.take();
        while let Some(node) = parent {
            let Ok(mut node) = Arc::try_unwrap(node) else {
                break;
            };
            parent = node.parent.take();
        }
    }
}

// Each cached view owns the graph's origin and input-history Arcs, so neither
// pointer can be reused while its key is retained. These are checkpoint tokens,
// never numeric term or address-class IDs.
#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
pub(in crate::kernel) struct InputKey {
    origin: usize,
    input: usize,
}
impl InputKey {
    pub(in crate::kernel) fn root(self) -> Self {
        Self { input: 0, ..self }
    }
}

pub(in crate::kernel) struct Checkpoints {
    origin: Arc<()>,
    cursor: Option<Arc<History>>,
    finished: bool,
}

fn key(origin: &Arc<()>, history: &Option<Arc<History>>) -> InputKey {
    InputKey {
        origin: Arc::as_ptr(origin) as usize,
        input: history
            .as_ref()
            .map_or(0, |node| Arc::as_ptr(node) as usize),
    }
}

impl Iterator for Checkpoints {
    type Item = InputKey;
    fn next(&mut self) -> Option<Self::Item> {
        if self.finished {
            return None;
        }
        let result = key(&self.origin, &self.cursor);
        self.cursor = match &self.cursor {
            Some(node) => {
                crate::instrumentation::record_deterministic_work(1);
                node.parent.clone()
            }
            None => {
                self.finished = true;
                None
            }
        };
        Some(result)
    }
}

impl EqualityGraphState {
    pub(super) fn remember_input(&mut self, input: Input) {
        self.input_history = Some(Arc::new(History {
            depth: self.input_history.as_ref().map_or(1, |node| node.depth + 1),
            input,
            parent: self.input_history.clone(),
        }));
    }
}

impl EqualityGraph {
    /// Prepare a resource index at this lineage's initial input boundary.
    /// Only unconditional term metadata is shared. No proof context is changed
    /// or weakened: later inputs are applied into forks of this checkpoint.
    pub(in crate::kernel) fn input_root(&self) -> Self {
        let origin = self
            .state
            .lock()
            .expect("equality graph")
            .merge_origin
            .clone();
        Self {
            admitted: Default::default(),
            state: std::sync::Mutex::new(EqualityGraphState {
                merge_origin: origin,
                ..EqualityGraphState::default()
            }),
            logical_reads: self.logical_reads.clone(),
            resolve_stored_values: self.resolve_stored_values,
            records_derived_inputs: self.records_derived_inputs,
        }
    }

    pub(in crate::kernel) fn input_key(&self) -> InputKey {
        let state = self.state.lock().expect("equality graph");
        key(&state.merge_origin, &state.input_history)
    }

    pub(in crate::kernel) fn input_checkpoints(&self) -> Checkpoints {
        let state = self.state.lock().expect("equality graph");
        Checkpoints {
            origin: state.merge_origin.clone(),
            cursor: state.input_history.clone(),
            finished: false,
        }
    }

    /// Advance this private checkpoint by precisely the source's admitted
    /// equality delta. Registration-only unions are reconstructed locally.
    /// A sibling or weaker input is rejected before mutating the checkpoint.
    pub(in crate::kernel) fn append_inputs_from(&mut self, source: &Self) -> bool {
        let (origin, history) = {
            let state = source.state.lock().expect("equality graph");
            (state.merge_origin.clone(), state.input_history.clone())
        };
        let previous = {
            let state = self.state.get_mut().expect("equality graph");
            if !Arc::ptr_eq(&origin, &state.merge_origin) {
                return false;
            }
            state.input_history.clone()
        };
        let previous_depth = previous.as_ref().map_or(0, |node| node.depth);
        let mut cursor = history.clone();
        let mut pending = Vec::new();
        while !match (&cursor, &previous) {
            (None, None) => true,
            (Some(current), Some(previous)) => Arc::ptr_eq(current, previous),
            _ => false,
        } {
            let Some(node) = cursor else { return false };
            if node.depth <= previous_depth {
                return false;
            }
            crate::instrumentation::record_deterministic_work(1);
            pending.push(node.clone());
            cursor = node.parent.clone();
        }
        for node in pending.into_iter().rev() {
            match &node.input {
                Input::PointerReadValue(left, right) => {
                    self.add_checked_pointer_read_equality(left, right);
                }
                Input::Pointer(left, right) => {
                    self.add_pointer_equality(left, right);
                }
                Input::Address(left, right) => {
                    self.add_equality(left, right);
                }
                Input::Offset(left, right) => {
                    self.add_offset_equality(left, right);
                }
                Input::Machine(equality) => {
                    self.apply_machine_equality(equality);
                }
                Input::Integer(left, right) => {
                    self.add_integer_equality(left, right);
                }
                Input::Algebraic(left, right) => {
                    self.add_algebraic_equality(left.operand(), right.operand());
                }
                Input::CheckedRead(left, right) => self.add_checked_read_equality(left, right),
            }
        }
        // Retain the actual branch's input identity rather than the temporary
        // admission records made while applying into this derived graph.
        self.state.get_mut().expect("equality graph").input_history = history;
        true
    }
}

/// An immutable diagnostic checkpoint. Retaining the tail before a step also
/// handles queries that add checked evidence through a shared context.
pub(crate) struct ReadEqualityCheckpoint {
    origin: Arc<()>,
    history: Option<Arc<History>>,
}

pub(crate) struct ReadEqualityDelta {
    pub(crate) context_changed: bool,
    pub(crate) equalities: Vec<crate::kernel::Proposition>,
}

fn is_scalar_read(view: MachineOperandView<'_>) -> bool {
    view.written_read_point().is_some()
        || view
            .variable()
            .is_some_and(|v| crate::kernel::registered_load_kind_for_variable(v).is_some())
}

fn is_read_offset(offset: &AddressOffset) -> bool {
    let mut pending = vec![offset];
    while let Some(offset) = pending.pop() {
        match offset.view() {
            OffsetView::Add(left, right) => {
                pending.push(left);
                pending.push(right);
            }
            OffsetView::Int32Scaled { index: value, .. }
            | OffsetView::Int64Scaled { index: value, .. }
                if is_scalar_read(value.operand_view()) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

impl EqualityGraph {
    pub(in crate::kernel) fn read_equality_checkpoint(&self) -> ReadEqualityCheckpoint {
        let state = self.state.lock().expect("equality graph");
        ReadEqualityCheckpoint {
            origin: state.merge_origin.clone(),
            history: state.input_history.clone(),
        }
    }

    /// Inspect admission inputs only, without asking an equality query.
    /// Shared ancestry stops the walk before unrelated earlier history. For
    /// a rebuilt graph, its inputs were admitted anew in the selected step.
    pub(in crate::kernel) fn read_equalities_since(
        &self,
        checkpoint: &ReadEqualityCheckpoint,
    ) -> ReadEqualityDelta {
        let (origin, mut current) = {
            let state = self.state.lock().expect("equality graph");
            (state.merge_origin.clone(), state.input_history.clone())
        };
        let same_origin = Arc::ptr_eq(&origin, &checkpoint.origin);
        let mut previous = same_origin.then(|| checkpoint.history.clone()).flatten();
        let mut context_changed = !same_origin;
        let mut equalities = Vec::new();
        let reads = self.logical_reads.lock().expect("logical pointer reads");
        let is_read = |pointer: &Address| {
            pointer.as_loaded_value().is_some()
                || reads.definitions.contains_key(pointer)
                || is_read_offset(&pointer.offset)
        };
        let depth = |node: &Option<Arc<History>>| node.as_ref().map_or(0, |node| node.depth);
        while !match (&current, &previous) {
            (None, None) => true,
            (Some(current), Some(previous)) => Arc::ptr_eq(current, previous),
            _ => false,
        } {
            crate::instrumentation::record_deterministic_work(1);
            if depth(&previous) > depth(&current) {
                context_changed = true;
                previous = previous.as_ref().and_then(|node| node.parent.clone());
                continue;
            }
            if depth(&current) == depth(&previous) {
                context_changed = true;
                previous = previous.as_ref().and_then(|node| node.parent.clone());
            }
            let Some(node) = current else { break };
            let address_equality = |left: &Address, right: &Address| {
                crate::kernel::KernelTerm::address_equal([
                    left.shared().clone(),
                    right.shared().clone(),
                ])
            };
            let equality = match &node.input {
                Input::CheckedRead(left, right) => Some(address_equality(left, right)),
                Input::Address(left, right) if is_read(left) || is_read(right) => {
                    Some(address_equality(left, right))
                }
                Input::Offset(left, right) if is_read_offset(left) || is_read_offset(right) => {
                    Some(crate::kernel::KernelTerm::address_offset_equal_raw([
                        left.shared().clone(),
                        right.shared().clone(),
                    ]))
                }
                _ => None,
            };
            if let Some(equality) = equality {
                equalities.push(crate::kernel::Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::from_root(equality)
                        .expect("Boolean equality"),
                    true,
                ));
            }
            if let Input::Machine(equality) = &node.input
                && let Some(condition) = equality.read_condition()
            {
                equalities.push(crate::kernel::Proposition::condition_is(condition, true));
            }
            current = node.parent.clone();
        }
        equalities.reverse();
        ReadEqualityDelta {
            context_changed,
            equalities,
        }
    }
}

#[cfg(test)]
mod read_trace_tests {
    use super::*;
    use crate::kernel::{Proposition, StoredConditionTerm};

    fn pointer(id: u64) -> Address {
        Address::symbolic(Variable(id))
    }
    fn equality(left: Address, right: Address) -> Proposition {
        Proposition::condition_is(StoredConditionTerm::address_equal(&left, &right), true)
    }

    #[test]
    fn admitted_read_trace_excludes_query_registration_and_sibling_inputs() {
        let graph = EqualityGraph::default();
        let checkpoint = graph.read_equality_checkpoint();
        assert!(!graph.are_equal(&pointer(300_000), &pointer(300_001)));
        assert!(
            graph
                .read_equalities_since(&checkpoint)
                .equalities
                .is_empty()
        );
        let sibling = graph.clone();
        graph.add_checked_read_equality(&pointer(300_002), &pointer(300_003));
        let admitted = graph.read_equalities_since(&checkpoint);
        assert!(!admitted.context_changed);
        assert_eq!(
            admitted.equalities,
            vec![equality(pointer(300_002), pointer(300_003))]
        );
        assert!(
            sibling
                .read_equalities_since(&checkpoint)
                .equalities
                .is_empty()
        );
        let after = graph.read_equality_checkpoint();
        let restored = sibling.read_equalities_since(&after);
        assert!(restored.context_changed);
        assert!(restored.equalities.is_empty());
        sibling.add_checked_read_equality(&pointer(300_006), &pointer(300_007));
        let sibling_delta = sibling.read_equalities_since(&after);
        assert!(sibling_delta.context_changed);
        assert_eq!(
            sibling_delta.equalities,
            vec![equality(pointer(300_006), pointer(300_007))]
        );
        let rebuilt = EqualityGraph::default();
        rebuilt.add_checked_read_equality(&pointer(300_004), &pointer(300_005));
        let delta = rebuilt.read_equalities_since(&after);
        assert!(delta.context_changed);
        assert_eq!(
            delta.equalities,
            vec![equality(pointer(300_004), pointer(300_005))]
        );
    }

    #[test]
    fn admitted_read_trace_includes_ordinary_read_value_equalities() {
        let mut graph = EqualityGraph::default();
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let read = Address::loaded_value(&memory, &pointer(303_000));
        let checkpoint = graph.read_equality_checkpoint();
        graph.add_equality(&read, &pointer(303_001));
        graph.add_equality(&pointer(303_002), &pointer(303_003));
        assert_eq!(
            graph.read_equalities_since(&checkpoint).equalities,
            vec![equality(read, pointer(303_001))]
        );
    }

    #[test]
    fn written_read_deltas_keep_the_state_kind_and_wide_equality_spelling() {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let mut graph = EqualityGraph::default();
        let checkpoint = graph.read_equality_checkpoint();
        let point = ProgramPoint::at(&memory);
        let cell = pointer(305_002);
        let word = OldMachineTerm::var(Variable(305_003));
        let narrow = OldMachineTerm::read_named(point.clone(), cell.clone(), LoadKind::Int32);
        let wide = OldMachineTerm::read_named(point, cell, LoadKind::Bits64);
        assert!(graph.add_int32_equality(&narrow, &word));
        assert!(graph.add_uint64_equality(&word, &wide));
        let narrow = exact_read_comparison_input(&narrow);
        let wide = exact_read_comparison_input(&wide);
        let delta = graph.read_equalities_since(&checkpoint);
        assert_eq!(delta.equalities.len(), 2);
        for (fact, (format, expected)) in delta.equalities.iter().zip([
            (MachineIntegerType::Int32, [&narrow, &word]),
            (MachineIntegerType::Int64, [&word, &wide]),
        ]) {
            let Proposition::ConditionIs(field, true) = fact else {
                panic!("read equality")
            };
            assert_eq!(
                field.written_comparison_operands(),
                Some((format, CompareRelation::Equal, expected))
            );
        }
    }

    #[test]
    fn retained_scalar_inputs_replay_and_keep_the_read_delta_without_exports() {
        use crate::kernel::{
            KernelTerm, KernelTermExport, MachineBinaryOp, MachineOperandView as V,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let mut graph = EqualityGraph::default();
        let mut replay = graph.input_root();
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let read = V::Old(&OldMachineTerm::read_named(
            ProgramPoint::at(&memory),
            Box::new(pointer(305_000)),
            LoadKind::Int32,
        ))
        .retain(MachineIntegerType::Int32);
        let variable =
            V::Old(&OldMachineTerm::var(Variable(305_001))).retain(MachineIntegerType::Int32);
        let one = V::Old(&OldMachineTerm::constant(1)).retain(MachineIntegerType::Int32);
        let sum = KernelTerm::machine_binary_shared(
            MachineIntegerType::Int32,
            MachineBinaryOp::Add,
            [variable, one].map(|term| {
                KernelTerm::retained_machine_operand(MachineIntegerType::Int32, term.operand_view())
            }),
        );
        let checkpoint = graph.read_equality_checkpoint();
        let exports = KernelTermExport::machine_export_count();
        assert!(!replay.are_int32_equal(read.operand_view(), V::Shared(&sum)));
        assert!(graph.add_int32_equality(read.operand_view(), V::Shared(&sum)));
        assert_eq!(graph.read_equalities_since(&checkpoint).equalities.len(), 1);
        assert!(replay.append_inputs_from(&graph));
        assert!(replay.are_int32_equal(read.operand_view(), V::Shared(&sum)));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn admitting_a_retained_read_keeps_its_descriptor_cold() {
        use crate::kernel::{KernelMemoryRead, KernelTermExport, MachineOperandView as V};
        let _session = crate::kernel::VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let point = ProgramPoint::starting_at(&memory).for_indexed_cell_read();
        let cell = pointer(305_012);
        for (format, kind) in [
            (MachineIntegerType::Int32, LoadKind::Int32),
            (MachineIntegerType::Int64, LoadKind::Bits64),
        ] {
            let read = KernelMemoryRead::at(point.clone(), &cell).scalar_operand(format, kind);
            let other = crate::kernel::test_terms::machine_variable(format, Variable(305_013));
            let exports = KernelTermExport::machine_export_count();
            let prepared = MachineEquality::prepare(format, [V::Shared(&read), V::Shared(&other)]);
            let [selected, _] = prepared.views();
            assert!(matches!(selected, V::Shared(_)));
            assert_eq!(
                selected.written_read_parts(),
                V::Shared(&read).written_read_parts()
            );
            assert!(prepared.may_have_pointer);
            assert!(!read.has_cached_machine_leaf());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn machine_history_replays_the_selected_read_at_its_own_width() {
        use crate::kernel::{KernelTermExport, KernelTermImport, MachineOperandView as V};
        let _session = crate::kernel::VerificationSession::enter();
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let cell = pointer(305_010);
        let value = OldMachineTerm::var(Variable(305_011));
        for (format, kind) in [
            (MachineIntegerType::Int32, LoadKind::Int32),
            (MachineIntegerType::Int64, LoadKind::Bits64),
        ] {
            let read =
                OldMachineTerm::read_named(ProgramPoint::at(&memory), Box::new(cell.clone()), kind);
            let selected = exact_read_comparison_input(&read);
            let root = KernelTermImport::for_exact_field_inputs().machine(format, &read);
            let other = KernelTermImport::default().machine(format, &value);
            let wide = format == MachineIntegerType::Int64;
            for operands in [
                [V::Old(&value), V::Old(&read)],
                [V::Shared(&other), V::Shared(&root)],
            ] {
                let mut graph = EqualityGraph::default();
                let sibling = graph.clone();
                let mut replay = graph.input_root();
                let checkpoint = graph.read_equality_checkpoint();
                let exports = KernelTermExport::machine_export_count();
                let [a, b] = operands;
                assert!(if wide {
                    graph.add_uint64_equality(a, b)
                } else {
                    graph.add_int32_equality(a, b)
                });
                assert!(replay.append_inputs_from(&graph));
                for branch in [&graph, &graph.clone(), &replay] {
                    assert_eq!(branch.are_uint64_equal(&read, &value), wide);
                    assert_eq!(branch.are_int32_equal(&read, &value), !wide);
                }
                assert!(!sibling.are_int32_equal(&read, &value));
                assert!(!sibling.are_uint64_equal(&read, &value));
                let delta = replay.read_equalities_since(&checkpoint);
                let [Proposition::ConditionIs(premise, true)] = delta.equalities.as_slice() else {
                    panic!("one read premise")
                };
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert_eq!(
                    premise.written_comparison_operands(),
                    Some((format, CompareRelation::Equal, [&value, &selected]))
                );
            }
        }
    }

    #[test]
    fn query_local_machine_union_is_absent_from_replayed_history() {
        use crate::kernel::{
            KernelTerm, KernelTermImport, MachineBinaryOp, MachineOperandView as V,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let [x, y, z] = [305_020, 305_021, 305_022].map(|id| {
            KernelTermImport::default().machine(format, &OldMachineTerm::var(Variable(id)))
        });
        let sum =
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [x.clone(), y.clone()]);
        let difference =
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Subtract, [sum, z.clone()]);
        let mut graph = EqualityGraph::default();
        let mut sibling = graph.input_root();
        assert!(graph.add_int32_equality(V::Shared(&y), V::Shared(&z)));
        assert_eq!(graph.checking_word32_root(&difference, |_| None), x);
        assert!(graph.are_int32_equal(V::Shared(&difference), V::Shared(&x)));
        assert!(sibling.append_inputs_from(&graph));
        assert!(sibling.are_int32_equal(V::Shared(&y), V::Shared(&z)));
        assert!(!sibling.are_int32_equal(V::Shared(&difference), V::Shared(&x)));
    }

    #[test]
    fn admitted_read_trace_includes_read_values_carried_as_offsets() {
        let mut graph = EqualityGraph::default();
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let load = OldMachineTerm::read_named(
            ProgramPoint::at(&memory),
            Box::new(pointer(304_000)),
            LoadKind::Int32,
        );
        let (variable, _) = crate::kernel::load_variable_for_term(&load).unwrap();
        let read = AddressOffset::scaled_int32_node(OldMachineTerm::var(variable), 4);
        let target = AddressOffset::constant(8);
        let checkpoint = graph.read_equality_checkpoint();
        graph.add_offset_equality(&read, &target);
        let delta = graph.read_equalities_since(&checkpoint);
        let [Proposition::ConditionIs(stored, true)] = delta.equalities.as_slice() else {
            panic!("expected one offset equality");
        };
        let root = stored.root().expect("retained offset equality");
        assert!(!root.has_cached_native_argument());
        assert_eq!(
            stored,
            &StoredConditionTerm::written_offset_equal(&read, &target)
        );
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/kernel/equality_graph/inputs/read_trace_tests.rs");
    }
}
