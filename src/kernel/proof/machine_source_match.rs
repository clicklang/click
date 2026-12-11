//! Query-local structural matching of a selected machine source.
//!
//! Opaque native leaves use the existing native equality rule, but their
//! enclosing shared DAG is never exported. These keys are matching evidence,
//! not new term identities: the original typed operands and states survive.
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
    Native(OldMachineTerm),
    Application(std::sync::Arc<PureApplicationIdentity>),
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
/// A node key with its hash computed once, when the key is built.
///
/// Building the hash charges the native payload as well as shared-node
/// visits. Only selected opaque leaves use deep native keys, once per input
/// node. The map rehashes only the stored value, so a table's growth and
/// probing never charge work: the charge sequence depends on the input alone.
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
    resolve_registered_loads: bool,
    sources: HashMap<MachineIntegerType, KernelTerm>,
    nodes: HashMap<u64, usize>,
    keys: HashMap<Key, usize>,
}
impl<'a> MachineSourceMatcher<'a> {
    pub(in crate::kernel) fn new(source: MachineOperandView<'a>) -> Self {
        Self {
            source,
            resolve_registered_loads: false,
            sources: HashMap::new(),
            nodes: HashMap::new(),
            keys: HashMap::new(),
        }
    }

    pub(in crate::kernel) fn with_registered_load_resolution(mut self, enabled: bool) -> Self {
        self.resolve_registered_loads = enabled;
        self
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
        Some(self.key(&source)? == self.key(term)?)
    }

    fn key(&mut self, root: &KernelTerm) -> Option<usize> {
        if let Some(&key) = self.nodes.get(&root.id()) {
            return Some(key);
        }
        let mut pending = vec![(root, false)];
        while let Some((term, finish)) = pending.pop() {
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
                KernelTermNode::MachineIf { arguments } => arguments[1..].iter().collect(),
                KernelTermNode::MachineBinary { arguments, .. } => arguments.iter().collect(),
                KernelTermNode::MachineUnary { operand, .. }
                | KernelTermNode::MachineCast { operand, .. } => vec![operand],
                _ => Vec::new(),
            };
            if !finish && !children.is_empty() {
                pending.push((term, true));
                pending.extend(children.into_iter().map(|node| (node, false)));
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
                KernelTermNode::MachineIf { arguments } => Shape::If(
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
                    Shape::Application(application.identity())
                }
                KernelTermNode::MachineObservationInput { observation, .. }
                    if let Some((name, slots)) = observation.written_call_parts() =>
                {
                    Shape::WrittenWordCall(ScalarStorageKey::for_written_call(name, slots))
                }
                node @ KernelTermNode::WrittenMachine(_)
                    if let Some((name, slots)) = node.written_word_slots() =>
                {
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
                    Shape::Application(SharedPureApplication::identity_for_written_slots(
                        name, slots,
                    ))
                }
                _ if let Some((destination, value)) =
                    MachineOperandView::Shared(term).boolean_conversion() =>
                {
                    Shape::BoolCast(destination, value)
                }
                _ if let Some((destination, value)) =
                    MachineOperandView::Shared(term).stored_integer_conversion() =>
                {
                    Shape::IntegerToMachine(destination, value)
                }
                KernelTermNode::MachineWordCall { name, arguments } => Shape::WordCall(
                    name.clone(),
                    arguments.iter().map(|arg| self.nodes[&arg.id()]).collect(),
                ),
                KernelTermNode::IntegerAddress { .. } => {
                    Shape::Native(term.machine_conversion_leaf()?.clone())
                }
                KernelTermNode::Call { .. } => Shape::Application(term.machine_call_identity()?),
                KernelTermNode::MachineObservationInput { .. }
                | KernelTermNode::ApplicationCount(_)
                | KernelTermNode::WrittenMachine(_) => {
                    let value = term
                        .machine_conversion_leaf()
                        .expect("retained native machine leaf");
                    if matches!(
                        value,
                        OldMachineTerm::If { .. } | OldMachineTerm::Cast { .. }
                    ) {
                        // A written operand and a selected goal can store the same
                        // guard, arms or cast input on opposite sides of this boundary.
                        let KernelType::Program(ty) = term.ty() else {
                            return None;
                        };
                        let format = MachineIntegerType::from_program_type(*ty)?;
                        let selected = KernelTerm::retained_machine_operand(
                            format,
                            MachineOperandView::Old(value),
                        );
                        let key = self.key(&selected)?;
                        self.nodes.insert(term.id(), key);
                        continue;
                    }
                    if let OldMachineTerm::ClickFunctionApplication {
                        name, arguments, ..
                    } = value
                    {
                        Shape::Application(SharedPureApplication::identity_for(name, arguments))
                    } else {
                        Shape::Native(value.clone())
                    }
                }
                // A numeric observation retains the cell and decoding, while
                // its node omits the producer's written-point annotation.
                KernelTermNode::MemoryLoad {
                    point,
                    address,
                    kind,
                    ..
                } => Shape::Read(point.read_key(), address.clone(), *kind),
                KernelTermNode::Variable(variable)
                    if self.resolve_registered_loads
                        && crate::kernel::is_load_variable(variable) =>
                {
                    if let KernelType::Program(ty) = term.ty()
                        && let Some(format) = MachineIntegerType::from_program_type(*ty)
                        && let Some(read) =
                            crate::kernel::eval::registered_scalar_read_term(variable, format)
                    {
                        let key = self.key(&read)?;
                        self.nodes.insert(term.id(), key);
                        continue;
                    }
                    Shape::Atom(term.clone())
                }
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
    fn machine_match_source_reads_scrutinee_and_wide_binders_without_export() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let source = |payload, unsigned_binding| {
            let mut scrutinee = KernelMatch::test_scrutinee(vec![
                AlgebraicValueType::Program(ProgramType::Int128),
                AlgebraicValueType::Program(ProgramType::UInt128),
            ]);
            scrutinee.node = AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: vec![
                    AlgebraicValue::Program(
                        crate::kernel::MachineIntegerType::Int128.symbolic_value(payload),
                    ),
                    AlgebraicValue::Program(
                        crate::kernel::MachineIntegerType::UInt128
                            .symbolic_value(Variable(1_006_617)),
                    ),
                ],
            };
            OldMachineTerm::AlgebraicMatch {
                scrutinee: Box::new(scrutinee),
                arms: vec![AlgebraicBitvectorMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![
                        AlgebraicValue::Program(
                            crate::kernel::MachineIntegerType::Int128
                                .symbolic_value(Variable(1_006_618)),
                        ),
                        AlgebraicValue::Program(
                            crate::kernel::MachineIntegerType::UInt128
                                .symbolic_value(unsigned_binding),
                        ),
                    ],
                    binding_names: Default::default(),
                    body: OldMachineTerm::constant(5),
                }],
            }
        };
        let payload = Variable(1_006_615);
        let binding = Variable(1_006_616);
        let native = source(payload, binding);
        let mut matcher = MachineSourceMatcher::new(MachineOperandView::Old(&native));
        let machine_exports = KernelTermExport::machine_export_count();
        let algebraic_exports = KernelTermExport::algebraic_export_count();
        for (candidate, expected) in [
            (source(payload, binding), true),
            (source(Variable(1_006_619), binding), false),
            (source(payload, Variable(1_006_620)), false),
        ] {
            let root = KernelTermImport::default().machine(format, &candidate);
            assert_eq!(matcher.matches(format, &root), Some(expected));
        }
        assert_eq!(KernelTermExport::machine_export_count(), machine_exports);
        assert_eq!(
            KernelTermExport::algebraic_export_count(),
            algebraic_exports
        );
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
        let source = |name: &str, variable, read_cell: &Address, reverse: bool| {
            let mut arguments = vec![
                OldMachineTerm::var(variable),
                OldMachineTerm::PureFunctionApplication {
                    name: "inner".into(),
                    arguments: vec![OldMachineTerm::read_named(
                        point.clone(),
                        read_cell.clone(),
                        LoadKind::UInt16,
                    )],
                },
            ];
            if reverse {
                arguments.reverse();
            }
            OldMachineTerm::PureFunctionApplication {
                name: name.into(),
                arguments,
            }
        };
        let native = source(name, variable, &cell, false);
        let mut matcher = MachineSourceMatcher::new(MachineOperandView::Old(&native));
        for candidate in [
            source(name, variable, &cell, false),
            source("different_name", variable, &cell, false),
            source(name, Variable(variable.0 + 1), &cell, false),
            source(name, variable, &cell, true),
            source(
                name,
                variable,
                &Address::symbolic(Variable(1_006_615)),
                false,
            ),
        ] {
            for root in [
                KernelTerm::written_machine_operand(format, &candidate),
                KernelTerm::machine_observation_leaf(
                    format,
                    SharedMachineIntegerTerm::intern(format, candidate.clone()),
                ),
            ] {
                let operand = MachineOperandView::Shared(&root);
                assert!(operand.boolean_conversion().is_none());
                assert!(operand.integer_conversion().is_none());
                assert!(!root.node().written_call_has_native_output());
                assert_eq!(matcher.matches(format, &root), Some(candidate == native));
                assert!(!root.node().written_call_has_native_output());
            }
            assert!(
                !matcher.sources[&format]
                    .node()
                    .written_call_has_native_output()
            );
        }
        let retained = &matcher.sources[&format];
        let (_, slots) = MachineOperandView::Shared(retained).word_call().unwrap();
        let (format, _, nested) = slots.nested_call(1).unwrap();
        assert_eq!(format, None);
        assert!(nested.argument(0).unwrap().1.reads_written_cell(
            &point,
            cell.shared(),
            LoadKind::UInt16
        ));
        assert!(!retained.node().written_call_has_native_output());
        assert_eq!(KernelTermExport::machine(retained).unwrap(), native);
    }

    #[test]
    fn mixed_call_observation_sources_select_the_retained_application_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let observe = |amount| {
            let input = OldMachineTerm::ClickFunctionApplication {
                name: "observed_source".into(),
                arguments: vec![PureFunctionArgument::Integer(
                    IntegerTerm::constant_i64(amount).into(),
                )],
                declared: crate::kernel::DeclaredResultType::int32(),
            };
            let observation = SharedMachineIntegerTerm::intern(format, input);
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
        let native = OldMachineTerm::ClickFunctionApplication {
            name: name.into(),
            arguments: vec![PureFunctionArgument::Value(crate::kernel::int32(
                OldMachineTerm::var(var),
            ))],
            declared: crate::kernel::DeclaredResultType::int32(),
        };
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
        let mut matcher = MachineSourceMatcher::new(MachineOperandView::Old(&native));
        let exports = KernelTermExport::machine_export_count();
        for (root, expected) in [
            (&matched, true),
            (&other_variable, false),
            (&other_type, false),
        ] {
            assert!(!root.has_cached_machine_leaf());
            assert_eq!(matcher.matches(format, root), Some(expected));
            assert!(!root.has_cached_machine_leaf());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn machine_call_source_reads_retained_boolean_and_float_arguments() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let guard = SharedPureApplication::intern_fixture(
            "nested_guard".into(),
            vec![PureFunctionArgument::Value(ProgramValue::UInt16(
                crate::kernel::RetainedUInt16::from_written_word(OldMachineTerm::var(Variable(
                    1_006_628,
                ))),
            ))],
        );
        let stored = KernelTermImport::for_exact_field_inputs().boolean_call(&guard);
        let float = OldMachineTerm::AlgebraicMatch {
            scrutinee: Box::new(KernelMatch::test_scrutinee(vec![])),
            arms: vec![AlgebraicBitvectorMatchArm {
                variant: "Arm".into(),
                bindings: vec![],
                binding_names: Default::default(),
                body: OldMachineTerm::constant(0x4000_0000),
            }],
        };
        let retained_float =
            KernelTermImport::for_exact_field_inputs().float(KernelFloatType::Float32, &float);
        let source_application = SharedPureApplication::intern_fixture(
            "written_float_argument".into(),
            vec![PureFunctionArgument::Value(crate::kernel::float32(
                float.clone(),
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
        let written = |to| OldMachineTerm::ClickFunctionApplication {
            name: "with_guard".into(),
            arguments: vec![
                PureFunctionArgument::Value(ProgramValue::from_written_bool(
                    OldMachineTerm::BoolCast {
                        to,
                        value: StoredConditionTerm::from_written_call(&guard),
                    },
                )),
                PureFunctionArgument::Value(crate::kernel::float32(float.clone())),
                PureFunctionArgument::Integer(number.clone()),
            ],
            declared: crate::kernel::DeclaredResultType::int32(),
        };
        for (carrier, matches) in [
            (MachineIntegerType::UInt8, true),
            (MachineIntegerType::UInt32, false),
        ] {
            let source = written(carrier);
            let mut matcher = MachineSourceMatcher::new(MachineOperandView::Old(&source));
            for typed in &typed {
                assert_eq!(matcher.matches(format, typed), Some(matches));
                assert!(!typed.has_cached_machine_leaf());
            }
            let Some(WrittenWordSlot::MixedCall(call)) =
                matcher.sources[&format].node().written_word_slot()
            else {
                panic!("expected a written mixed call");
            };
            assert!(!call.has_native_output());
        }
        assert!(!retained_float.has_cached_native_argument());
        assert!(!source_application.has_written_scalar_argument_output(0));
        assert!(!source_application.has_native_call_output());
        assert!(!guard.has_written_scalar_argument_output(0));
        assert!(!guard.has_native_call_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelMatch::scalar_output_count(), arms);
    }

    #[test]
    fn source_matching_reads_mixed_machine_call_keys_without_built_output() {
        use crate::kernel::{IntegerTerm, KernelTermImport, SharedIntegerTerm};

        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt32;
        let name = "checked_mixed_machine_source";
        let variable = Variable(1_006_611);
        let integer = |value| SharedIntegerTerm::from(IntegerTerm::constant_i64(value));
        let native = OldMachineTerm::ClickFunctionApplication {
            name: name.into(),
            arguments: vec![
                PureFunctionArgument::Value(ProgramValue::UInt32(
                    crate::kernel::RetainedUInt32::from_written_word(OldMachineTerm::var(variable)),
                )),
                PureFunctionArgument::Integer(integer(9)),
            ],
            declared: crate::kernel::DeclaredResultType::int32(),
        };
        let mut matcher = MachineSourceMatcher::new(MachineOperandView::Old(&native));
        for (value, expected) in [(9, true), (8, false)] {
            let integer = KernelTermImport::default().integer(&integer(value));
            let root = KernelTerm::fixture_call(
                KernelType::Program(format.program_type()),
                name.into(),
                vec![
                    KernelTerm::variable(KernelType::Program(format.program_type()), variable),
                    integer,
                ],
            );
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
                fields: vec![AlgebraicValue::Program(crate::kernel::int32(
                    OldMachineTerm::AlgebraicMatch {
                        scrutinee: Box::new(KernelMatch::test_scrutinee(vec![])),
                        arms: vec![AlgebraicBitvectorMatchArm {
                            variant: "Arm".into(),
                            bindings: vec![],
                            binding_names: Default::default(),
                            body,
                        }],
                    },
                ))],
            };
            value
        };
        let pointer = Pointer::new(
            Address::symbolic(Variable(1_006_625)),
            ProgramType::Int32Pointer,
        );
        let point =
            |block| ProgramPoint::at(&intern_memory(SymbolicMemory::new().with_block(block, 8)));
        let first = point("first_descriptor_read");
        let second = point("second_descriptor_read");
        let expected = OldMachineTerm::ClickFunctionApplication {
            name: name.into(),
            arguments: vec![
                PureFunctionArgument::algebraic(payload(OldMachineTerm::constant(3))),
                PureFunctionArgument::Value(ProgramValue::Pointer(pointer.clone())),
                PureFunctionArgument::ArrayRef {
                    point: Some(first.clone()),
                    pointer: ProgramValue::Pointer(pointer.clone()),
                    element_type: ProgramType::Int32,
                },
            ],
            declared: crate::kernel::DeclaredResultType::int32(),
        };
        let pointer = KernelTerm::shared_pointer_value(pointer.shared().clone());
        let mut matcher = MachineSourceMatcher::new(MachineOperandView::Old(&expected));
        let exports = KernelTermExport::machine_export_count();
        let algebraic = KernelTermExport::algebraic_export_count();
        let arms = KernelMatch::scalar_output_count();
        for (body, point, matches) in [
            (3, first.clone(), true),
            (4, first, false),
            (3, second, false),
        ] {
            let payload = KernelTermImport::for_exact_field_inputs()
                .algebraic(&payload(OldMachineTerm::constant(body)));
            let array = KernelTerm::shared_array_reference(
                Some(point),
                pointer.clone(),
                ProgramType::Int32,
            );
            let call = KernelTerm::fixture_call(
                KernelType::Program(format.program_type()),
                name.into(),
                vec![payload.clone(), pointer.clone(), array.clone()],
            );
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
        let pointer = Pointer::new(
            Address::symbolic(Variable(999464)),
            ProgramType::Int32Pointer,
        );
        let values = [pointer.clone(), pointer].map(|pointer| {
            let application = SharedPureApplication::intern_fixture(
                "bool_source".into(),
                vec![PureFunctionArgument::Value(ProgramValue::Pointer(pointer))],
            );
            OldMachineTerm::bool_cast_stored(
                MachineIntegerType::Int32,
                StoredConditionTerm::from_written_call(&application),
            )
        });
        assert_eq!(values[0], values[1]);
        let root = KernelTermImport::default()
            .machine_arithmetic(MachineIntegerType::Int32, &values[1])
            .unwrap();
        assert!(!root.has_cached_machine_leaf());
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            MachineSourceMatcher::new(MachineOperandView::Old(&values[0]))
                .matches(MachineIntegerType::Int32, &root),
            Some(true)
        );
        assert!(!root.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn integer_conversion_sources_preserve_the_written_operand_and_destination() {
        let _session = VerificationSession::enter();
        let variable = Variable(1_006_630);
        let observation = MachineIntegerType::Int32;
        let destination = MachineIntegerType::UInt16;
        let operand: SharedIntegerTerm = IntegerTerm::var(variable).into();
        let native = OldMachineTerm::IntegerToMachine {
            destination,
            value: operand.clone(),
        };
        let written = KernelTermImport::default()
            .boolean_call_operand(PureFunctionArgument::Integer(operand.clone()));
        let converted = |to, value| {
            KernelTerm::integer_to_machine(to, value)
                .unwrap()
                .with_machine_observation_type(observation)
        };
        let mut matcher = MachineSourceMatcher::new(MachineOperandView::Old(&native));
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
        let opaque = |memory: SharedMemory, name| OldMachineTerm::If {
            condition: crate::kernel::StoredConditionTerm::variable(Variable(name)),
            then_term: OldMachineTerm::read_named(
                ProgramPoint::at(&memory),
                pointer.clone(),
                LoadKind::Int32,
            )
            .into(),
            else_term: OldMachineTerm::var(Variable(1006600)).into(),
        };
        let from = opaque(memory.clone(), 1006601);
        for ty in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
            let wrap = |v| OldMachineTerm::Cast {
                spelling: MachineCastSpelling::Generic,
                from: MachineIntegerType::Int32,
                to: ty,
                value: OldMachineTerm::add(v, OldMachineTerm::var(Variable(1006602))).into(),
            };
            let source = wrap(from.clone());
            for (candidate, expected) in [
                (wrap(from.clone()), true),
                (wrap(opaque(later.clone(), 1006601)), false),
                (wrap(opaque(memory.clone(), 1006603)), false),
            ] {
                let root =
                    KernelTerm::retained_machine_operand(ty, MachineOperandView::Old(&candidate));
                let exports = KernelTermExport::machine_export_count();
                let mut matcher = MachineSourceMatcher::new(MachineOperandView::Old(&source));
                assert_eq!(matcher.matches(ty, &root), Some(expected));
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert_eq!(KernelTermExport::machine(&root).unwrap(), candidate);
            }
        }
    }
}
