//! Query-local structural matching of a selected machine source.
//!
//! Opaque leaves contribute their stored keys. Shared children contribute
//! local indices, so matching leaves the original producers and states intact.
use crate::kernel::execution_value::storage_keys::{
    AlgebraicStorageKey, ScalarStorageKey, algebraic_for_root,
};
use crate::kernel::program_point::ReadKey;
use crate::kernel::*;
use std::collections::HashMap;
use std::hash::{Hash, Hasher};

#[derive(Eq, PartialEq, Hash)]
enum Shape {
    Atom(KernelTerm),
    Read(ReadKey, SharedAddress, LoadKind),
    Fold(Variable, Variable, [usize; 4]),
    Match(
        AlgebraicStorageKey,
        Vec<(String, Vec<AlgebraicStorageKey>, usize)>,
    ),
    If(StoredConditionTerm, [usize; 2]),
    BoolCast(MachineIntegerType, StoredConditionTerm),
    IntegerToMachine(MachineIntegerType, SharedIntegerTerm),
    Scalar(ScalarStorageKey),
    Application(
        Option<MachineIntegerType>,
        std::sync::Arc<PureApplicationIdentity>,
    ),
    WordCall(String, Vec<usize>),
    WrittenWordCall(ScalarStorageKey),
    Binary(MachineIntegerType, MachineBinaryOp, [usize; 2]),
    Unary(MachineIntegerType, MachineUnaryOp, usize),
    Cast(
        MachineCastSpelling,
        MachineIntegerType,
        MachineIntegerType,
        usize,
    ),
}

impl Shape {
    // The surrounding key records the type of this observation. A change
    // of observation must also keep the declaration of the producing call.
    fn application(
        result: &DeclaredResultType,
        identity: std::sync::Arc<PureApplicationIdentity>,
    ) -> Self {
        Self::Application(
            result.get().and_then(KernelType::machine_integer_type),
            identity,
        )
    }

    fn typed_call(root: &KernelTerm) -> Option<Self> {
        Some(Self::application(
            root.declared_result(),
            root.machine_call_identity()?,
        ))
    }
}

/// A node key with its hash computed once, when the key is built.
///
/// Charge each field when the node is built. Table growth and probing
/// reuse the stored hash, keeping the charge independent of table capacity.
#[derive(Eq, PartialEq)]
struct Key {
    hash: u64,
    ty: KernelType,
    shape: Shape,
}
impl Key {
    fn new(ty: KernelType, shape: Shape) -> Self {
        struct Charged(std::hash::DefaultHasher);
        impl Hasher for Charged {
            fn finish(&self) -> u64 {
                self.0.finish()
            }
            fn write(&mut self, bytes: &[u8]) {
                crate::instrumentation::record_deterministic_work(bytes.len().div_ceil(8));
                self.0.write(bytes);
            }
        }
        let mut state = Charged(std::hash::DefaultHasher::new());
        ty.hash(&mut state);
        shape.hash(&mut state);
        Self {
            hash: state.finish(),
            ty,
            shape,
        }
    }
}
impl Hash for Key {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.hash);
    }
}

pub(in crate::kernel) struct MachineSourceMatcher<'a> {
    source: MachineOperandView<'a>,
    sources: HashMap<MachineIntegerType, KernelTerm>,
    nodes: HashMap<u64, usize>,
    keys: HashMap<Key, usize>,
}
impl<'a> MachineSourceMatcher<'a> {
    pub(in crate::kernel) fn new(source: MachineOperandView<'a>) -> Self {
        Self {
            source,
            sources: HashMap::new(),
            nodes: HashMap::new(),
            keys: HashMap::new(),
        }
    }

    /// Operator children already have both observation types. Match
    /// those roots directly, without reinterpreting either child.
    #[cfg(test)]
    pub(super) fn same_roots(source: &'a KernelTerm, other: &KernelTerm) -> Option<bool> {
        let mut matcher = Self::new(MachineOperandView::Shared(source));
        matcher.matches_roots(source, other)
    }

    pub(in crate::kernel) fn matches(
        &mut self,
        format: MachineIntegerType,
        term: &KernelTerm,
    ) -> Option<bool> {
        let source = self
            .sources
            .entry(format)
            .or_insert_with(|| KernelTerm::retained_machine_operand(format, self.source))
            .clone();
        self.matches_roots(&source, term)
    }

    fn written_call(root: &KernelTerm) -> Option<(&str, &[WrittenWordSlot])> {
        match root.node() {
            KernelTermNode::MachineObservationInput { observation, .. } => {
                observation.written_call_parts()
            }
            node @ KernelTermNode::WrittenMachine(_) => node.written_word_slots(),
            _ => None,
        }
    }

    pub(super) fn matches_roots(
        &mut self,
        source: &KernelTerm,
        other: &KernelTerm,
    ) -> Option<bool> {
        use KernelTermNode as N;
        // A direct call already has an exact key. Only a retained
        // observation or written input can hide that head. Those still
        // go through the structural reader below.
        match (source.node(), other.node()) {
            (N::Call { .. }, N::Call { .. }) => {
                if crate::instrumentation::deadline_exceeded_with_work(1) {
                    return None;
                }
                return Some(
                    source.ty() == other.ty()
                        && Shape::typed_call(source)? == Shape::typed_call(other)?,
                );
            }
            (N::Call { .. }, node) | (node, N::Call { .. })
                if !matches!(
                    node,
                    N::MachineObservationInput { .. } | N::WrittenMachine(_) | N::ImportedScalar(_)
                ) =>
            {
                return (!crate::instrumentation::deadline_exceeded_with_work(1)).then_some(false);
            }
            _ => {}
        }
        if Self::written_call(source).is_some()
            && let Some((name, slots)) = Self::written_call(other)
        {
            if source.ty() != other.ty() {
                return Some(false);
            }
            return source
                .scalar_storage_key()
                .matches_written_call(name, slots);
        }
        Some(self.key(source)? == self.key(other)?)
    }

    fn key(&mut self, root: &KernelTerm) -> Option<usize> {
        enum Task {
            Visit(KernelTerm, bool),
            Alias(u64, u64),
        }
        let mut pending = vec![Task::Visit(root.clone(), false)];
        while let Some(task) = pending.pop() {
            let (term, finish) = match task {
                Task::Visit(ref term, finish) => (term, finish),
                Task::Alias(id, producer) => {
                    self.nodes.insert(id, self.nodes[&producer]);
                    continue;
                }
            };
            if crate::instrumentation::deadline_exceeded_with_work(1) {
                return None;
            }
            if self.nodes.contains_key(&term.id()) {
                continue;
            }
            let children: Vec<_> = match term.node() {
                KernelTermNode::Match(matched) => matched.arguments[1..].iter().collect(),
                KernelTermNode::Fold(fold) => fold.arguments.iter().collect(),
                KernelTermNode::MachineWordCall { arguments, .. } => arguments.iter().collect(),
                KernelTermNode::If { arguments } => arguments[1..].iter().collect(),
                KernelTermNode::MachineBinary { arguments, .. } => arguments.iter().collect(),
                KernelTermNode::MachineUnary { operand, .. }
                | KernelTermNode::MachineCast { operand, .. } => vec![operand],
                _ => Vec::new(),
            };
            if !finish && !children.is_empty() {
                pending.push(Task::Visit(term.clone(), true));
                pending.extend(
                    children
                        .into_iter()
                        .map(|node| Task::Visit(node.clone(), false)),
                );
                continue;
            }
            let shape = match term.node() {
                KernelTermNode::Match(matched) => Shape::Match(
                    algebraic_for_root(&matched.arguments[0]),
                    matched
                        .arms
                        .iter()
                        .zip(&matched.arguments[1..])
                        .map(|(arm, body)| {
                            (
                                arm.variant.clone(),
                                arm.bindings
                                    .iter()
                                    .map(AlgebraicStorageKey::field)
                                    .collect(),
                                self.nodes[&body.id()],
                            )
                        })
                        .collect(),
                ),
                KernelTermNode::Fold(fold) => Shape::Fold(
                    fold.accumulator,
                    fold.item,
                    fold.arguments
                        .each_ref()
                        .map(|child| self.nodes[&child.id()]),
                ),
                KernelTermNode::If { arguments } => Shape::If(
                    crate::kernel::StoredConditionTerm::from_root(arguments[0].clone())?,
                    [
                        self.nodes[&arguments[1].id()],
                        self.nodes[&arguments[2].id()],
                    ],
                ),
                KernelTermNode::MachineBinary {
                    format,
                    operator,
                    arguments,
                } => Shape::Binary(
                    *format,
                    *operator,
                    arguments.each_ref().map(|a| self.nodes[&a.id()]),
                ),
                KernelTermNode::MachineUnary {
                    format,
                    operator,
                    operand,
                } => Shape::Unary(*format, *operator, self.nodes[&operand.id()]),
                KernelTermNode::MachineCast {
                    encoding,
                    source,
                    destination,
                    operand,
                } => Shape::Cast(*encoding, *source, *destination, self.nodes[&operand.id()]),
                KernelTermNode::MachineObservationInput { observation, .. }
                    if let Some(application) = observation.captured_machine_application() =>
                {
                    Shape::application(application.declared(), application.identity())
                }
                _ if let Some((name, slots)) = Self::written_call(term) => {
                    Shape::WrittenWordCall(ScalarStorageKey::for_written_call(name, slots))
                }
                node if let Some(WrittenWordSlot::Read(read, _)) = node.written_word_slot() => {
                    let (point, address, kind) = read.written_read_parts();
                    Shape::Read(point.selected_read_key()?, address.shared().clone(), kind)
                }
                _ if let Some(WrittenWordSlot::MixedCall(call)) =
                    term.node().written_word_slot() =>
                {
                    let (name, slots) = call.parts();
                    Shape::application(
                        call.declared(),
                        SharedPureApplication::identity_for_written_slots(name, slots),
                    )
                }
                KernelTermNode::MachineObservationInput { .. } => {
                    let KernelType::Program(ty) = term.ty() else {
                        return None;
                    };
                    let producer = term
                        .retained_observation_producer()
                        .with_machine_observation_type(MachineIntegerType::from_program_type(*ty)?);
                    pending.push(Task::Alias(term.id(), producer.id()));
                    pending.push(Task::Visit(producer, false));
                    continue;
                }
                KernelTermNode::WrittenMachine(_) => match term.node().written_word_slot()? {
                    WrittenWordSlot::BoolCast(destination, guard, _) => {
                        Shape::BoolCast(*destination, guard.clone())
                    }
                    WrittenWordSlot::IntegerConversion(integer, destination, _) => {
                        Shape::IntegerToMachine(*destination, integer.clone())
                    }
                    slot @ WrittenWordSlot::Produced(_) => {
                        let KernelType::Program(ty) = term.ty() else {
                            return None;
                        };
                        let producer = slot.opened(MachineIntegerType::from_program_type(*ty)?);
                        pending.push(Task::Alias(term.id(), producer.id()));
                        pending.push(Task::Visit(producer, false));
                        continue;
                    }
                    WrittenWordSlot::Leaf(..)
                    | WrittenWordSlot::Address(..)
                    | WrittenWordSlot::Float(_) => Shape::Scalar(term.scalar_storage_key()),
                    WrittenWordSlot::Read(..)
                    | WrittenWordSlot::MixedCall(_)
                    | WrittenWordSlot::Call(_) => unreachable!("read or application handled above"),
                },
                KernelTermNode::BoolCast {
                    destination,
                    operand,
                } => Shape::BoolCast(
                    *destination,
                    StoredConditionTerm::from_root(operand.clone())?,
                ),
                KernelTermNode::IntegerToMachine {
                    destination,
                    operand,
                } => Shape::IntegerToMachine(
                    *destination,
                    SharedIntegerTerm::from_root(
                        crate::kernel::machine_integer::comparison::written_integer_operand_root(
                            operand,
                        )
                        .clone(),
                    ),
                ),
                KernelTermNode::MachineWordCall { name, arguments } => Shape::WordCall(
                    name.clone(),
                    arguments.iter().map(|arg| self.nodes[&arg.id()]).collect(),
                ),
                KernelTermNode::IntegerAddress { .. } | KernelTermNode::ApplicationCount(_) => {
                    Shape::Scalar(term.scalar_storage_key())
                }
                KernelTermNode::Call { .. } => Shape::typed_call(term)?,
                // A numeric observation retains the cell and decoding, while
                // its node omits the producer's written-point annotation.
                KernelTermNode::MemoryLoad {
                    point,
                    address,
                    kind,
                    ..
                } => Shape::Read(point.read_key(), address.clone(), *kind),
                _ => Shape::Atom(term.clone()),
            };
            let next = self.keys.len();
            let key = *self
                .keys
                .entry(Key::new(term.ty().clone(), shape))
                .or_insert(next);
            if crate::instrumentation::deadline_exceeded_with_work(0) {
                return None;
            }
            self.nodes.insert(term.id(), key);
        }
        Some(self.nodes[&root.id()])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::test_terms as roots;

    mod scaling_tests {
        include!("../../scaling_tests/kernel/proof/machine_source_match/tests.rs");
    }

    #[test]
    fn source_matching_respects_the_callee_through_a_change_of_observation() {
        use MachineIntegerType::{Int32, UInt32};
        let _session = VerificationSession::enter();
        let call = |format| {
            let f = PureFunctionSignature::new(
                "projection".into(),
                vec![],
                KernelType::machine_integer(format),
            )
            .unwrap();
            KernelTerm::call(&f, vec![]).unwrap()
        };
        let observed = call(UInt32).with_machine_observation_type(Int32);
        let direct = call(Int32);
        assert_ne!(observed, direct);
        // Matching a root directly and matching it as a child must use
        // the same declaration as congruence registration.
        let parent = |arg| roots::int32_add(arg, roots::int32_literal(1));
        for [a, b] in [
            [observed.clone(), direct.clone()],
            [parent(observed), parent(direct)],
        ] {
            assert_eq!(MachineSourceMatcher::same_roots(&a, &a), Some(true));
            assert_eq!(MachineSourceMatcher::same_roots(&a, &b), Some(false));
        }
    }

    /// Work is charged when a key is built, never when the table grows or
    /// probes. A table's growth follows its random hash seed, so charging
    /// there moved where a work budget ran out from one run to the next.
    #[test]
    fn matching_charges_the_same_work_for_each_new_node_as_the_table_grows() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let source = crate::kernel::test_terms::int32_variable(1_006_700);
        let mut matcher = MachineSourceMatcher::new(MachineOperandView::Shared(&source));
        assert_eq!(matcher.matches(format, &source), Some(true));
        let charges = (0..200)
            .map(|offset| {
                let other = crate::kernel::test_terms::int32_variable(1_006_701 + offset);
                let (matched, work) = crate::instrumentation::measure_deterministic_work(|| {
                    matcher.matches(format, &other)
                });
                assert_eq!(matched, Some(false));
                work
            })
            .collect::<Vec<_>>();
        assert!(
            charges.iter().all(|work| *work == charges[0]),
            "{charges:?}"
        );
    }

    #[test]
    fn selected_read_source_matches_its_integer_observation_only_at_the_same_cell_and_kind() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let slot = Address::symbolic(Variable(1_006_611));
        let neighbor = Address::symbolic(Variable(1_006_612));
        let before = intern_memory(SymbolicMemory::new());
        let after = intern_memory(SymbolicMemory::new().store(
            slot.clone(),
            crate::kernel::test_terms::int32_literal_value(1),
        ));
        let read = |state: &SharedMemory, address: &Address, kind| {
            KernelTerm::scalar_read_descriptor(format, &ProgramPoint::at(state), address, kind)
                .expect("selected scalar read")
        };
        let written = read(&before, &slot, LoadKind::Int32);
        let observation =
            SharedMachineIntegerTerm::observe_shared(format, written.clone()).unwrap();
        let observed = observation.shared_operand().unwrap();
        assert_ne!(&written, observed);
        let owned = KernelTerm::from_owned_machine_read(
            format,
            WrittenMachineRead::named(
                ProgramPoint::at(&before),
                Box::new(slot.clone()),
                LoadKind::Int32,
            ),
        );
        let exports = KernelTermExport::machine_export_count();
        for (source, equivalent) in [
            (&written, observed),
            (observed, &written),
            (&owned, observed),
            (observed, &owned),
        ] {
            let mut matcher = MachineSourceMatcher::new(MachineOperandView::Shared(source));
            assert_eq!(matcher.matches(format, equivalent), Some(true));
            for different in [
                read(&after, &slot, LoadKind::Int32),
                read(&before, &neighbor, LoadKind::Int32),
                read(&before, &slot, LoadKind::UInt32),
            ] {
                assert_eq!(matcher.matches(format, &different), Some(false));
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn pointer_and_count_sources_match_only_their_own_producer_without_export() {
        let _session = VerificationSession::enter();
        let [a, b] = [1_006_632, 1_006_633]
            .map(|id| roots::integer_address(&Address::symbolic(Variable(id))));
        let [x, y] = ["source_count", "other_count"].map(|name| {
            KernelTerm::application_count(&SharedPureApplication::intern_fixture(
                name.into(),
                Vec::new(),
            ))
        });
        let inputs = [&a, &b, &x, &y];
        let exports = KernelTermExport::machine_export_count();
        for (i, &source) in inputs.iter().enumerate() {
            let mut matcher = MachineSourceMatcher::new(MachineOperandView::Shared(source));
            for (j, &other) in inputs.iter().enumerate() {
                assert_eq!(
                    matcher.matches(MachineIntegerType::UInt64, other),
                    Some(i == j)
                );
                assert!(!other.has_exported_machine_leaf());
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn machine_match_source_reads_scrutinee_and_wide_binders_without_export() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let source = |payload, unsigned_binding| {
            let schema = KernelMatch::test_scrutinee(vec![
                AlgebraicValueType::Program(ProgramType::Int128),
                AlgebraicValueType::Program(ProgramType::UInt128),
            ]);
            let field = |ty, variable| KernelTerm::variable(KernelType::Program(ty), variable);
            let scrutinee = KernelConstructor::fixture(
                schema.algebraic_type,
                "Arm".into(),
                vec![
                    field(ProgramType::Int128, payload),
                    field(ProgramType::UInt128, Variable(1_006_617)),
                ],
            )
            .into_term();
            KernelMatch::test_arm(
                scrutinee,
                vec![
                    field(ProgramType::Int128, Variable(1_006_618)),
                    field(ProgramType::UInt128, unsigned_binding),
                ],
                Default::default(),
                crate::kernel::test_terms::int32_literal(5),
            )
            .into_term()
        };
        let payload = Variable(1_006_615);
        let binding = Variable(1_006_616);
        let selected = source(payload, binding);
        let mut matcher = MachineSourceMatcher::new(MachineOperandView::Shared(&selected));
        let machine_exports = KernelTermExport::machine_export_count();
        let algebraic_exports = KernelTermExport::algebraic_export_count();
        for (candidate, expected) in [
            (source(payload, binding), true),
            (source(Variable(1_006_619), binding), false),
            (source(payload, Variable(1_006_620)), false),
        ] {
            assert_eq!(matcher.matches(format, &candidate), Some(expected));
        }
        assert_eq!(KernelTermExport::machine_export_count(), machine_exports);
        assert_eq!(
            KernelTermExport::algebraic_export_count(),
            algebraic_exports
        );
    }

    #[test]
    fn nested_word_call_matches_the_selected_scalar_slots_in_order() {
        use crate::kernel::test_terms as roots;
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let call = |name: &str, values: [u32; 2]| {
            roots::word_call_with_mixed_slots(
                format,
                "outer",
                name,
                values.into_iter().map(|bits| {
                    crate::kernel::ApplicationSlot::scalar_fixture(roots::int32_literal_value(bits))
                }),
                DeclaredResultType::int32(),
            )
        };
        let source = call("inner", [4, 7]);
        let mut matcher = MachineSourceMatcher::new(MachineOperandView::Shared(&source));
        let exports = KernelTermExport::machine_export_count();
        for (term, expected) in [
            (call("inner", [4, 7]), true),
            (call("inner", [7, 4]), false),
            (call("sibling", [4, 7]), false),
        ] {
            assert_eq!(matcher.matches(format, &term), Some(expected));
            let (_, [WrittenWordSlot::MixedCall(nested)]) =
                term.node().written_word_slots().unwrap()
            else {
                panic!("mixed argument");
            };
            assert!(!term.node().written_call_has_native_output());
            assert!(!nested.has_native_output());
            assert!(nested.parts().1.iter().all(|slot| matches!(slot,
                crate::kernel::primitives::ApplicationSlot::Scalar {output, ..} if output.get().is_none()
            )));
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn unsized_word_call_sources_match_without_building_written_output() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt32;
        let name = "unsized_machine_source";
        let variable = Variable(1_006_613);
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point()
            .for_exact_read();
        let cell = Address::symbolic(Variable(1_006_614));
        use crate::kernel::WrittenWordSlot as Slot;
        let source = KernelTerm::written_word_call(
            format,
            name.into(),
            [
                Slot::rewritten_argument(roots::machine_variable(format, variable)).unwrap(),
                Slot::untyped_call(
                    "inner".into(),
                    [Slot::rewritten_argument(roots::read_root(
                        MachineIntegerType::UInt16,
                        point.clone(),
                        cell.clone(),
                        LoadKind::UInt16,
                    ))
                    .unwrap()],
                ),
            ],
        );
        let exports = KernelTermExport::machine_export_count();
        let mut matcher = MachineSourceMatcher::new(MachineOperandView::Shared(&source));
        let other_cell = Address::symbolic(Variable(1_006_615));
        for (callee, id, address, reverse, expected) in [
            (name, variable, &cell, false, true),
            ("different_name", variable, &cell, false, false),
            (name, Variable(variable.0 + 1), &cell, false, false),
            (name, variable, &cell, true, false),
            (name, variable, &other_cell, false, false),
        ] {
            let read = roots::read_root(
                MachineIntegerType::UInt16,
                point.clone(),
                address.clone(),
                LoadKind::UInt16,
            );
            let mut arguments = [
                Slot::rewritten_argument(roots::machine_variable(format, id)).unwrap(),
                Slot::untyped_call("inner".into(), [Slot::rewritten_argument(read).unwrap()]),
            ];
            if reverse {
                arguments.reverse();
            }
            let candidate = KernelTerm::written_word_call(format, callee.into(), arguments);
            let observation =
                SharedMachineIntegerTerm::from_selected_word_call(format, &candidate).unwrap();
            for root in [
                candidate,
                KernelTerm::machine_observation_leaf(format, observation),
            ] {
                let operand = MachineOperandView::Shared(&root);
                assert!(operand.boolean_conversion().is_none());
                assert!(operand.integer_conversion().is_none());
                assert!(!root.node().written_call_has_native_output());
                assert_eq!(matcher.matches(format, &root), Some(expected));
                assert!(!root.node().written_call_has_native_output());
            }
            assert!(
                !matcher.sources[&format]
                    .node()
                    .written_call_has_native_output()
            );
        }
        let retained = &matcher.sources[&format];
        let (callee, slots) = MachineOperandView::Shared(retained).word_call().unwrap();
        assert_eq!(callee, name);
        assert_eq!(slots.len(), 2);
        assert_eq!(slots.argument(0).unwrap().1.variable(), Some(&variable));
        let (format, callee, nested) = slots.nested_call(1).unwrap();
        assert_eq!(callee, "inner");
        assert_eq!(nested.len(), 1);
        assert_eq!(format, None);
        assert!(nested.argument(0).unwrap().1.reads_written_cell(
            &point,
            cell.shared(),
            LoadKind::UInt16
        ));
        assert!(!retained.node().written_call_has_native_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn mixed_call_observation_sources_select_the_retained_application_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let observe = |amount| {
            let input = roots::click_call(
                "observed_source",
                vec![PureFunctionArgument::Integer(
                    IntegerTerm::constant_i64(amount).into(),
                )],
                crate::kernel::DeclaredResultType::int32(),
            );
            let observation = SharedMachineIntegerTerm::observe_call_root(format, input).unwrap();
            let application = observation.captured_machine_application().unwrap().clone();
            let integer: SharedIntegerTerm = IntegerTerm::Machine(observation).into();
            (integer.root().children()[0].clone(), application)
        };
        let (source, source_application) = observe(17);
        let mut matcher = MachineSourceMatcher::new(MachineOperandView::Shared(&source));
        for (amount, expected) in [(17, true), (8, false)] {
            let (candidate, application) = observe(amount);
            assert_eq!(matcher.matches(format, &candidate), Some(expected));
            assert!(!application.has_native_call_output());
        }
        assert!(!source_application.has_native_call_output());
    }

    #[test]
    fn machine_call_source_matches_typed_arguments_without_caching_a_native_call() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let var = Variable(1_006_610);
        let name = "checked_machine_source";
        let native = crate::kernel::KernelTermImport::default().machine_call(
            format,
            &crate::kernel::SharedPureApplication::slot_fixture(
                name.into(),
                &[crate::kernel::ApplicationSlot::scalar_fixture(
                    roots::int32_value(roots::int32_var(var)),
                )],
            ),
        );
        let call = |argument_type, variable| {
            KernelTerm::fixture_call(
                KernelType::Program(format.program_type()),
                name.into(),
                vec![KernelTerm::variable(
                    KernelType::Program(argument_type),
                    variable,
                )],
            )
        };
        let matched = call(ProgramType::Int32, var);
        let other_variable = call(ProgramType::Int32, Variable(var.0 + 1));
        let other_type = call(ProgramType::UInt32, var);
        let mut matcher = MachineSourceMatcher::new(MachineOperandView::Shared(&native));
        let exports = KernelTermExport::machine_export_count();
        for (root, expected) in [
            (&matched, true),
            (&other_variable, false),
            (&other_type, false),
        ] {
            assert!(!root.has_cached_machine_leaf());
            assert_eq!(matcher.matches(format, root), Some(expected));
            // A matched source is this call's root: it may retain its
            // application, never an exported word.
            assert!(!root.has_exported_machine_leaf());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn machine_call_source_reads_retained_boolean_and_float_arguments() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let guard = SharedPureApplication::intern_fixture(
            "nested_guard".into(),
            vec![PureFunctionArgument::from(ProgramValue::UInt16(
                crate::kernel::RetainedUInt16::variable(Variable(1_006_628)),
            ))],
        );
        let stored = KernelTermImport::for_exact_field_inputs().boolean_call(&guard);
        let retained_float = KernelMatch::test_arm(
            KernelTermImport::for_exact_field_inputs()
                .algebraic(&KernelMatch::test_scrutinee(vec![])),
            vec![],
            Default::default(),
            KernelFloatType::Float32.literal_from_bits(0x4000_0000),
        )
        .into_term();
        let source_application = SharedPureApplication::intern_fixture(
            "written_float_argument".into(),
            vec![PureFunctionArgument::from(crate::kernel::float32(
                retained_float.clone(),
            ))],
        );
        let exports = KernelTermExport::machine_export_count();
        let arms = KernelMatch::scalar_output_count();
        let selected = KernelTermImport::for_exact_field_inputs()
            .boolean_call(&source_application)
            .children()[0]
            .clone();
        assert_eq!(selected.ty(), &KernelType::Program(ProgramType::Float32));
        assert_eq!(
            selected
                .written_scalar_slot()
                .and_then(crate::kernel::RetainedProgramValue::root),
            Some(&retained_float),
        );
        let number: SharedIntegerTerm = IntegerTerm::constant_i64(11).into();
        let typed = [retained_float.clone(), selected].map(|argument| {
            KernelTerm::fixture_call(
                KernelType::Program(format.program_type()),
                "with_guard".into(),
                vec![stored.clone(), argument, number.root().clone()],
            )
        });
        let written = |to| {
            roots::click_call(
                "with_guard",
                vec![
                    PureFunctionArgument::from(ProgramValue::Bool(
                        crate::kernel::RetainedBool::cast(
                            to,
                            &StoredConditionTerm::from_written_call(&guard),
                        ),
                    )),
                    PureFunctionArgument::from(crate::kernel::float32(retained_float.clone())),
                    PureFunctionArgument::Integer(number.clone()),
                ],
                crate::kernel::DeclaredResultType::int32(),
            )
        };
        for (carrier, matches) in [
            (MachineIntegerType::UInt8, true),
            (MachineIntegerType::UInt32, false),
        ] {
            let source = written(carrier);
            let mut matcher = MachineSourceMatcher::new(MachineOperandView::Shared(&source));
            for typed in &typed {
                assert_eq!(matcher.matches(format, typed), Some(matches));
                assert!(!typed.has_exported_machine_leaf());
            }
            let source = &matcher.sources[&format];
            assert!(matches!(source.node(), KernelTermNode::Call { .. }));
            assert!(
                !source
                    .captured_machine_application()
                    .expect("call root application")
                    .has_native_call_output()
            );
        }
        assert!(!retained_float.has_cached_native_argument());
        assert!(!source_application.has_written_scalar_argument_output(0));
        assert!(!source_application.has_native_call_output());
        assert!(!guard.has_written_scalar_argument_output(0));
        assert!(!guard.has_native_call_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelMatch::scalar_output_count(), arms);
    }

    // Both sources below are calls declared at int32 and observed at
    // uint32. Keep the separately declared uint32 call as a negative case.
    fn mixed_call_readings(name: &str, arguments: Vec<KernelTerm>) -> [KernelTerm; 2] {
        let unsigned = KernelType::machine_integer(MachineIntegerType::UInt32);
        let signed = KernelType::machine_integer(MachineIntegerType::Int32);
        [
            KernelTerm::fixture_call(signed, name.into(), arguments.clone())
                .with_machine_observation_type(MachineIntegerType::UInt32),
            KernelTerm::fixture_call(unsigned, name.into(), arguments),
        ]
    }

    #[test]
    fn source_matching_reads_mixed_machine_call_keys_without_built_output() {
        use crate::kernel::{IntegerTerm, KernelTermImport, SharedIntegerTerm};

        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt32;
        let name = "checked_mixed_machine_source";
        let variable = Variable(1_006_611);
        let integer = |value| SharedIntegerTerm::from(IntegerTerm::constant_i64(value));
        let native = roots::click_call(
            name,
            vec![
                PureFunctionArgument::from(roots::uint32_value(roots::uint32_var(variable))),
                PureFunctionArgument::Integer(integer(9)),
            ],
            crate::kernel::DeclaredResultType::int32(),
        )
        .with_machine_observation_type(format);
        let mut matcher = MachineSourceMatcher::new(MachineOperandView::Shared(&native));
        for (value, expected) in [(9, true), (8, false)] {
            let integer = KernelTermImport::default().integer(&integer(value));
            let [root, other_declaration] = mixed_call_readings(
                name,
                vec![
                    KernelTerm::variable(KernelType::Program(format.program_type()), variable),
                    integer,
                ],
            );
            assert_eq!(matcher.matches(format, &other_declaration), Some(false));
            assert!(!other_declaration.has_cached_machine_leaf());
            assert!(!root.has_cached_machine_leaf());
            assert_eq!(matcher.matches(format, &root), Some(expected));
            assert!(!root.has_cached_machine_leaf());
        }
    }

    #[test]
    fn mixed_call_source_reads_algebraic_pointer_and_array_arguments() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt32;
        let name = "mixed_descriptor_source";
        let payload = |body| {
            let mut value =
                KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)]);
            value.node = AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: vec![AlgebraicValue::Program(roots::int32_value(
                    KernelMatch::test_arm(
                        KernelTermImport::for_exact_field_inputs()
                            .algebraic(&KernelMatch::test_scrutinee(vec![])),
                        vec![],
                        Default::default(),
                        roots::int32_literal(body),
                    )
                    .into_term(),
                ))],
            };
            value
        };
        let pointer = Pointer::new(
            Address::symbolic(Variable(1_006_625)),
            ProgramType::Int32.ptr(),
        );
        let point =
            |block| ProgramPoint::at(&intern_memory(SymbolicMemory::new().with_block(block, 8)));
        let first = point("first_descriptor_read");
        let second = point("second_descriptor_read");
        let expected = roots::click_call(
            name,
            vec![
                PureFunctionArgument::algebraic(payload(3)),
                PureFunctionArgument::from(ProgramValue::Pointer(pointer.clone())),
                PureFunctionArgument::ArrayRef {
                    point: Some(first.clone()),
                    pointer: ProgramValue::Pointer(pointer.clone()),
                    element_type: ProgramType::Int32,
                },
            ],
            crate::kernel::DeclaredResultType::int32(),
        )
        .with_machine_observation_type(format);
        let pointer = KernelTerm::shared_pointer_value(pointer.shared().clone());
        let mut matcher = MachineSourceMatcher::new(MachineOperandView::Shared(&expected));
        let exports = KernelTermExport::machine_export_count();
        let algebraic = KernelTermExport::algebraic_export_count();
        let arms = KernelMatch::scalar_output_count();
        for (body, point, matches) in [
            (3, first.clone(), true),
            (4, first, false),
            (3, second, false),
        ] {
            let payload = KernelTermImport::for_exact_field_inputs().algebraic(&payload(body));
            let array = KernelTerm::shared_array_reference(
                Some(point),
                pointer.clone(),
                ProgramType::Int32,
            )
            .unwrap();
            let [call, other_declaration] =
                mixed_call_readings(name, vec![payload.clone(), pointer.clone(), array.clone()]);
            assert_eq!(matcher.matches(format, &other_declaration), Some(false));
            assert!(!other_declaration.has_cached_machine_leaf());
            assert_eq!(matcher.matches(format, &call), Some(matches));
            assert!(!call.has_cached_machine_leaf());
            for argument in [&payload, &pointer, &array] {
                assert!(!argument.has_cached_native_argument());
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelTermExport::algebraic_export_count(), algebraic);
        assert_eq!(KernelMatch::scalar_output_count(), arms);
    }

    #[test]
    fn boolean_cast_sources_keep_native_argument_equality() {
        let _session = VerificationSession::enter();
        let values = [999464, 999464, 999465].map(|id| {
            let pointer = Pointer::new(Address::symbolic(Variable(id)), ProgramType::Int32.ptr());
            let application = SharedPureApplication::intern_fixture(
                "bool_source".into(),
                vec![PureFunctionArgument::from(ProgramValue::Pointer(pointer))],
            );
            KernelTerm::bool_cast(
                MachineIntegerType::Int32,
                StoredConditionTerm::from_written_call(&application).kernel_operand(),
            )
            .unwrap()
        });
        // The two producers retain separate call payloads. The cast compares
        // their stored conditions using the identity of the pointer argument.
        let guards = values.each_ref().map(|value| {
            MachineOperandView::Shared(value)
                .boolean_conversion()
                .expect("Boolean cast")
        });
        assert_eq!(guards[0], guards[1]);
        assert_ne!(guards[0], guards[2]);
        let root = &values[1];
        assert!(!root.has_cached_machine_leaf());
        let exports = KernelTermExport::machine_export_count();
        let mut matcher = MachineSourceMatcher::new(MachineOperandView::Shared(&values[0]));
        assert_eq!(matcher.matches(MachineIntegerType::Int32, root), Some(true));
        assert_eq!(
            matcher.matches(MachineIntegerType::Int32, &values[2]),
            Some(false)
        );
        assert!(values.iter().all(|value| !value.has_cached_machine_leaf()));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn integer_conversion_sources_preserve_the_written_operand_and_destination() {
        let _session = VerificationSession::enter();
        let variable = Variable(1_006_630);
        let observation = MachineIntegerType::Int32;
        let destination = MachineIntegerType::UInt16;
        let operand: SharedIntegerTerm = IntegerTerm::var(variable).into();
        let native = roots::integer_to_machine(destination, operand.clone())
            .with_machine_observation_type(observation);
        let written = KernelTermImport::default()
            .boolean_call_operand(PureFunctionArgument::Integer(operand.clone()));
        let converted = |to, value| {
            KernelTerm::integer_to_machine(to, value)
                .unwrap()
                .with_machine_observation_type(observation)
        };
        let mut matcher = MachineSourceMatcher::new(MachineOperandView::Shared(&native));
        let exports = KernelTermExport::integer_export_count();
        for (candidate, expected) in [
            (converted(destination, written.clone()), true),
            (converted(destination, operand.root().clone()), true),
            (converted(MachineIntegerType::Int16, written), false),
            (
                converted(
                    destination,
                    KernelTerm::variable(KernelType::Integer, Variable(variable.0 + 1)),
                ),
                false,
            ),
        ] {
            assert_eq!(matcher.matches(observation, &candidate), Some(expected));
            assert!(!candidate.has_cached_machine_leaf());
        }
        assert_eq!(KernelTermExport::integer_export_count(), exports);
    }

    #[test]
    fn selected_opaque_sources_keep_types_states_and_refusals() {
        let _session = VerificationSession::enter();
        let memory = intern_memory(SymbolicMemory::new().with_block("opaque-source", 16));
        let later = intern_memory(memory.memory().clone().with_block("later", 16));
        let pointer = SymbolicMemory::global_pointer("opaque-source");
        let opaque = |memory: SharedMemory, name| {
            roots::machine_if(
                &StoredConditionTerm::variable(Variable(name)),
                roots::int32_read(ProgramPoint::at(&memory), pointer.clone()),
                roots::int32_variable(1006600),
            )
        };
        let from = opaque(memory.clone(), 1006601);
        for ty in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
            let wrap = |v| {
                roots::machine_cast(
                    MachineIntegerType::Int32,
                    ty,
                    roots::folded_add(v, roots::int32_variable(1006602)),
                )
            };
            let source = wrap(from.clone());
            for (root, expected) in [
                (wrap(from.clone()), true),
                (wrap(opaque(later.clone(), 1006601)), false),
                (wrap(opaque(memory.clone(), 1006603)), false),
            ] {
                let exports = KernelTermExport::machine_export_count();
                let mut matcher = MachineSourceMatcher::new(MachineOperandView::Shared(&source));
                assert_eq!(matcher.matches(ty, &root), Some(expected));
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert_eq!(root == source, expected);
                let source = SharedMachineIntegerTerm::observe_call_root(ty, root.clone()).unwrap();
                let argument = PureFunctionArgument::from(source.clone());
                let imported = KernelTermImport::for_exact_field_inputs().argument(&argument);
                assert_eq!(imported, root);
                assert_eq!(matcher.matches(ty, &imported), Some(expected));
                assert!(!source.has_boxed_operand());
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }
}
