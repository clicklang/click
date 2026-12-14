//! Borrowed conversion operands at the existing pointer-index selectors.
//! Fingerprints select candidates only; their policies and cache are unchanged.
use super::*;
use crate::kernel::{FloatOperandView, KernelFloatType, WrittenWordSlot};
use std::hash::{Hash, Hasher};

pub(super) fn machine_conversion(
    value: MachineOperandView<'_>,
) -> Option<(ProgramType, ProgramType, FloatOperandView<'_>)> {
    match value {
        MachineOperandView::Shared(root) => {
            let KernelTermNode::FloatConvert {
                source,
                destination,
                operand,
            } = root.node()
            else {
                return None;
            };
            MachineIntegerType::from_program_type(*destination)?;
            Some((
                *source,
                *destination,
                FloatOperandView::from_shared(operand)?,
            ))
        }
        MachineOperandView::Old(OldMachineTerm::PureFunctionApplication { name, arguments }) => {
            let [operand] = arguments.as_slice() else {
                return None;
            };
            let (source, destination) =
                crate::kernel::primitives::float_conversion::numeric_float_conversion_types(name)?;
            MachineIntegerType::from_program_type(destination)?;
            Some((
                source,
                destination,
                FloatOperandView::Native(KernelFloatType::from_program_type(source)?, operand),
            ))
        }
        _ => None,
    }
}

pub(super) fn fingerprint(root: FloatOperandView<'_>, policy: OperandFingerprintPolicy) -> u64 {
    let key = |value: FloatOperandView<'_>, policy| match value {
        FloatOperandView::Shared(root) => (policy, true, root.id(), value.format()),
        FloatOperandView::Native(format, value) => (
            policy,
            false,
            value as *const OldMachineTerm as usize as u64,
            format,
        ),
    };
    let mut values = std::collections::HashMap::new();
    let mut pending = vec![(root, policy, false)];
    while let Some((value, policy, finish)) = pending.pop() {
        crate::instrumentation::record_deterministic_work(1);
        if values.contains_key(&key(value, policy)) {
            continue;
        }
        if let FloatOperandView::Shared(root) = value
            && let Some(hash) =
                OPERAND_FINGERPRINTS.with(|memo| memo.borrow().get(&(policy, root.id())).copied())
        {
            values.insert(key(value, policy), hash);
            continue;
        }
        let mut hash = std::collections::hash_map::DefaultHasher::new();
        value.format().hash(&mut hash);
        let children = if let Some(conversion) = value.conversion() {
            0u8.hash(&mut hash);
            conversion.source_type().hash(&mut hash);
            if let Some(format) = KernelFloatType::from_program_type(conversion.source_type()) {
                vec![match conversion.shared() {
                    Some(root) => FloatOperandView::Shared(root),
                    None => FloatOperandView::Native(
                        format,
                        conversion.native().expect("native conversion"),
                    ),
                }]
            } else {
                let operand = match conversion.shared() {
                    Some(root) => MachineOperandView::Shared(root),
                    None => {
                        MachineOperandView::Old(conversion.native().expect("native conversion"))
                    }
                };
                // The existing scalar selector owns integer syntax. Scoped scalar
                // forms retain its selected native boundary until the closure audit.
                let scalar = if let MachineOperandView::Shared(root) = operand
                    && matches!(
                        root.node(),
                        KernelTermNode::ImportedScalar(_)
                            | KernelTermNode::MachineObservationInput { .. }
                            | KernelTermNode::WrittenMachine(_)
                    ) {
                    operand_fingerprint(MachineOperandView::Old(legacy_numeric(root)), policy)
                } else if let MachineOperandView::Shared(root) = operand
                    && matches!(
                        root.node(),
                        KernelTermNode::If { .. }
                            | KernelTermNode::Fold(_)
                            | KernelTermNode::Match(_)
                    )
                {
                    let native = crate::kernel::KernelTermExport::machine(root)
                        .expect("scoped integer operand");
                    operand_fingerprint(MachineOperandView::Old(&native), policy)
                } else {
                    operand_fingerprint(operand, policy)
                };
                scalar.hash(&mut hash);
                Vec::new()
            }
        } else if let Some(operand) = value.negate() {
            1u8.hash(&mut hash);
            vec![operand]
        } else if let Some((operator, arguments)) = value.binary() {
            2u8.hash(&mut hash);
            // The existing memory-blind selector omits float operators;
            // exact state syntax keeps them. Preserve both candidate policies.
            if matches!(policy, OperandFingerprintPolicy::MemoryState(_)) {
                operator.hash(&mut hash);
            }
            arguments.to_vec()
        } else if value.is_call() {
            // Calls keep exact argument syntax even under the memory-blind
            // selector. Child fingerprints are stable across sessions; root
            // ids are only memo keys, never fingerprint values.
            4u8.hash(&mut hash);
            let mut children = Vec::new();
            match value {
                FloatOperandView::Native(
                    _,
                    OldMachineTerm::ClickFunctionApplication {
                        name, arguments, ..
                    },
                ) => {
                    name.hash(&mut hash);
                    arguments.len().hash(&mut hash);
                    for argument in arguments {
                        if let PureFunctionArgument::Value(value) = argument
                            && let Some(view) = FloatOperandView::from_value(value)
                        {
                            1u8.hash(&mut hash);
                            children.push(view);
                        } else {
                            0u8.hash(&mut hash);
                            argument.hash(&mut hash);
                        }
                    }
                }
                FloatOperandView::Shared(root) => {
                    let KernelTermNode::FloatCall(call) = root.node() else {
                        unreachable!("float call");
                    };
                    call.name.hash(&mut hash);
                    call.arguments.len().hash(&mut hash);
                    for (argument, carrier) in
                        call.arguments.iter().zip(&call.shared_machine_arguments)
                    {
                        if let Some(view) = FloatOperandView::from_shared(argument) {
                            1u8.hash(&mut hash);
                            children.push(view);
                        } else {
                            0u8.hash(&mut hash);
                            if let Some(carrier) = carrier {
                                PureFunctionArgument::SharedMachine(carrier.clone())
                                    .hash(&mut hash);
                            } else {
                                // Selected mixed-family exact-payload adapter;
                                // typed float children above never export.
                                crate::kernel::KernelTermExport::default()
                                    .argument(argument)
                                    .expect("non-float call argument")
                                    .hash(&mut hash);
                            }
                        }
                    }
                }
                _ => unreachable!("float call"),
            }
            children
        } else {
            3u8.hash(&mut hash);
            // The exact spelling also identifies scoped matches in both indexes.
            // Without memory states a float leaf is identified only by this
            // tag; each candidate is checked exactly after lookup.
            if let OperandFingerprintPolicy::MemoryState(_) = policy {
                let native = value.written_operand().expect("float fingerprint operand");
                native.hash(&mut hash);
            }
            Vec::new()
        };
        let child_policy = if value.is_call() {
            OperandFingerprintPolicy::MemoryState(false)
        } else {
            policy
        };
        if !finish && !children.is_empty() {
            pending.push((value, policy, true));
            pending.extend(
                children
                    .into_iter()
                    .rev()
                    .map(|child| (child, child_policy, false)),
            );
            continue;
        }
        for child in children {
            values[&key(child, child_policy)].hash(&mut hash);
        }
        let hash = hash.finish();
        values.insert(key(value, policy), hash);
        if let FloatOperandView::Shared(root) = value {
            OPERAND_FINGERPRINTS.with(|memo| memo.borrow_mut().insert((policy, root.id()), hash));
        }
    }
    values[&key(root, policy)]
}

pub(super) fn collect_load_keys(root: &KernelTerm, keys: &mut BTreeSet<(AddressBase, u64)>) {
    let mut pending = vec![root];
    let mut seen = std::collections::HashSet::new();
    while let Some(root) = pending.pop() {
        if !seen.insert(root.id()) {
            continue;
        }
        crate::instrumentation::record_deterministic_work(1);
        match root.node() {
            // Calls and Integer comparisons are opaque to the transport index.
            KernelTermNode::BoolLiteral(_)
            | KernelTermNode::Variable(_)
            | KernelTermNode::IntegerCompare { .. }
            | KernelTermNode::Call { .. } => {}
            _ if let Some(value) = root.pointer_payload() => {
                let value = value.export().expect("written pointer comparison operand");
                for pointer in value.pointers() {
                    collect_pointer_offset_memory_load_keys(&pointer.offset, keys);
                }
                if let Some(PointerMetadata::ElementCount(count)) = value.metadata() {
                    collect_predicate_operand_load_keys(count, keys);
                }
            }
            KernelTermNode::PointerTermEqual { .. }
            | KernelTermNode::If { .. }
            | KernelTermNode::BoolEqual { .. }
            | KernelTermNode::FloatClassify { .. }
            | KernelTermNode::FloatIdentity { .. }
            | KernelTermNode::FloatCompare { .. } => pending.extend(root.children()),
            KernelTermNode::BoolCompare { .. } | KernelTermNode::BoolOverflow { .. } => {
                let (_, operands) = root
                    .machine_predicate_roots()
                    .expect("machine predicate operands");
                for operand in operands {
                    collect_predicate_operand_load_keys(operand, keys);
                }
            }
            KernelTermNode::AlgebraicEqual { .. } => {
                for side in BooleanOperandView::Shared(root)
                    .algebraic_equality_operands()
                    .expect("algebraic equality operands")
                {
                    side.for_each_algebraic_machine_operand(|view| {
                        visit_machine_operand_scoped_leaves(view, |term| {
                            collect_scoped_leaf_memory_load_keys(term, keys)
                        })
                    });
                }
            }
            _ if root.ty() == &KernelType::Bool => {
                // Use the field's written operands, even if it has a cached
                // standalone output from a different producer.
                collect_condition_atom_load_keys(
                    &crate::kernel::StoredConditionTerm::from_root(root.clone())
                        .ok_or("Boolean term")
                        .expect("selected guard"),
                    keys,
                );
            }
            KernelTermNode::FloatRead(read) => {
                collect_float_read_load_keys(
                    read.parts().1.written().expect("retained read address"),
                    keys,
                );
            }
            // Scalar read leaves cannot contribute to the float transport index.
            KernelTermNode::MemoryLoad { .. } => {}
            KernelTermNode::IntegerAddress { .. } => collect_bitvector_memory_load_keys(
                root.machine_conversion_leaf().expect("address"),
                keys,
            ),
            // These are opaque to the native memory-key walker too.
            KernelTermNode::FloatCall(_)
            | KernelTermNode::Match(_)
            | KernelTermNode::IntegerToMachine { .. }
            | KernelTermNode::ApplicationCount(_) => {}
            KernelTermNode::ImportedScalar(_)
            | KernelTermNode::MachineObservationInput { .. }
            | KernelTermNode::WrittenMachine(_) => {
                let native = legacy_numeric(root);
                collect_bitvector_memory_load_keys(native, keys);
            }
            _ => pending.extend(root.children()),
        }
    }
}

pub(super) fn collect_predicate_operand_load_keys(
    root: &KernelTerm,
    keys: &mut BTreeSet<(AddressBase, u64)>,
) {
    enum Item<'a> {
        Root(&'a KernelTerm),
        Slot(&'a WrittenWordSlot),
    }
    let mut pending = Vec::new();
    let mut first = Some(Item::Root(root));
    while let Some(item) = first.take().or_else(|| pending.pop()) {
        if matches!(item, Item::Slot(_)) {
            crate::instrumentation::record_deterministic_work(1);
        }
        match item {
            Item::Root(root) => {
                // Mixed Click applications are opaque to this index.
                let call = match root.node() {
                    KernelTermNode::Call { .. } => continue,
                    KernelTermNode::MachineObservationInput { observation, .. } => {
                        if observation.captured_machine_application().is_some() {
                            continue;
                        }
                        observation.written_call_parts()
                    }
                    node => node.written_word_slots(),
                };
                if let Some((_, slots)) = call {
                    pending.extend(slots.iter().rev().map(Item::Slot));
                    continue;
                }
                let view = match root.node() {
                    KernelTermNode::WrittenMachine(_) => {
                        root.retained_non_call_input().map(MachineOperandView::Old)
                    }
                    _ => Some(MachineOperandView::Shared(root)),
                };
                if let Some(view) = view {
                    visit_machine_operand_scoped_leaves(view, |leaf| {
                        collect_scoped_leaf_memory_load_keys(leaf, keys)
                    });
                }
            }
            Item::Slot(WrittenWordSlot::Call(call)) => {
                pending.extend(call.parts().1.iter().rev().map(Item::Slot));
            }
            Item::Slot(WrittenWordSlot::MixedCall(_)) => {}
            Item::Slot(WrittenWordSlot::Produced(producer)) if let Some(root) = producer.root() => {
                pending.push(Item::Root(root));
            }
            Item::Slot(WrittenWordSlot::Read(read, _)) => {
                let (_, address, kind) = read.written_read_parts();
                if matches!(kind, LoadKind::Float32 | LoadKind::Float64) {
                    collect_float_read_load_keys(address, keys);
                }
            }
            Item::Slot(WrittenWordSlot::Leaf(..) | WrittenWordSlot::IntegerConversion(..)) => {}
            Item::Slot(slot) => collect_bitvector_memory_load_keys(slot.written(), keys),
        }
    }
}

fn legacy_numeric(root: &KernelTerm) -> &OldMachineTerm {
    if let KernelTermNode::ImportedScalar(input) = root.node() {
        return input.value();
    }
    root.retained_machine_input().expect("numeric input")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn transport_read_collection_keeps_pure_and_mixed_call_outputs_cold() {
        use crate::kernel::{
            KernelTermImport, MachineCallWords, PureFunctionArgument, SharedMachineIntegerTerm,
            SharedPureApplication,
        };

        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let selected = Address::symbolic(Variable(996_113));
        let opaque = Address::symbolic(Variable(996_114));
        let read = |address, kind| OldMachineTerm::read_named(point.clone(), address, kind);
        let written = OldMachineTerm::PureFunctionApplication {
            name: "transport_word".into(),
            arguments: vec![OldMachineTerm::PureFunctionApplication {
                name: "nested_transport_word".into(),
                arguments: vec![
                    OldMachineTerm::var(Variable(996_115)),
                    read(selected.clone(), LoadKind::Float32),
                ],
            }],
        };
        let mixed_name = "opaque_transport_argument";
        let mixed_arguments = vec![
            PureFunctionArgument::Integer(IntegerTerm::constant_i64(7).into()),
            PureFunctionArgument::Value(crate::kernel::float64(
                crate::kernel::KernelTerm::float_read(
                    crate::kernel::KernelFloatType::Float64,
                    point.clone(),
                    opaque.shared().clone(),
                ),
            )),
        ];
        let application =
            SharedPureApplication::intern_fixture(mixed_name.into(), mixed_arguments.clone());
        let captured = SharedMachineIntegerTerm::intern(
            format,
            OldMachineTerm::ClickFunctionApplication {
                name: mixed_name.into(),
                arguments: mixed_arguments,
                declared: crate::kernel::DeclaredResultType::int32(),
            },
        );
        let captured_application = captured.captured_machine_application().unwrap().clone();
        for (word, mixed) in [
            (
                KernelTerm::owned_written_machine_operand(format, written.clone()),
                KernelTermImport::default().machine_call(format, &application),
            ),
            (
                KernelTerm::machine_observation_leaf(
                    format,
                    SharedMachineIntegerTerm::intern(format, written),
                ),
                KernelTerm::machine_observation_leaf(format, captured),
            ),
        ] {
            let (_, MachineCallWords::Written([WrittenWordSlot::Call(call)])) =
                MachineOperandView::Shared(&word).word_call().unwrap()
            else {
                panic!("one retained nested word call");
            };
            let (_, [_, WrittenWordSlot::Read(_, read_output)]) = call.parts() else {
                panic!("one bare variable and its written read sibling");
            };
            let condition = KernelTerm::boolean_comparison_raw(
                format,
                CompareRelation::Equal,
                [word.clone(), mixed],
            );
            let mut keys = BTreeSet::new();
            collect_load_keys(&condition, &mut keys);
            assert_eq!(
                keys,
                BTreeSet::from([(
                    selected.base.clone(),
                    memory_blind_pointer_fingerprint(&selected)
                )])
            );
            assert!(!word.node().written_call_has_native_output());
            assert!(!call.has_native_output());
            assert!(read_output.get().is_none());
            assert!(!application.has_native_call_output());
            assert!(!captured_application.has_native_call_output());
        }
    }

    #[test]
    fn conversion_index_fingerprints_preserve_float_operator_policy() {
        let _session = crate::kernel::VerificationSession::enter();
        let mut fingerprints = Vec::new();
        for operator in [
            crate::kernel::FloatBinaryOperator::Add,
            crate::kernel::FloatBinaryOperator::Multiply,
        ] {
            let native = OldMachineTerm::opaque_conversion(
                "c_float32_to_int32",
                crate::kernel::KernelFloatType::Float32.written_binary(
                    operator,
                    [
                        &OldMachineTerm::var(Variable(999990)),
                        &OldMachineTerm::var(Variable(999991)),
                    ],
                ),
            );
            let root = crate::kernel::KernelTermImport::default()
                .machine(MachineIntegerType::Int32, &native);
            let pair = (
                operand_fingerprint(
                    MachineOperandView::Shared(&root),
                    OperandFingerprintPolicy::MemoryBlind,
                ),
                operand_fingerprint(
                    MachineOperandView::Shared(&root),
                    OperandFingerprintPolicy::MemoryState(false),
                ),
            );
            assert_eq!(
                pair.0,
                operand_fingerprint(
                    MachineOperandView::Old(&native),
                    OperandFingerprintPolicy::MemoryBlind
                )
            );
            assert_eq!(
                pair.1,
                operand_fingerprint(
                    MachineOperandView::Old(&native),
                    OperandFingerprintPolicy::MemoryState(false)
                )
            );
            fingerprints.push(pair);
        }
        assert_eq!(fingerprints[0].0, fingerprints[1].0);
        assert_ne!(fingerprints[0].1, fingerprints[1].1);
    }

    #[test]
    fn conversion_index_fingerprints_preserve_integer_source_forms() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = OldMachineTerm::var(Variable(999986));
        for (source, scoped) in [
            (variable.clone(), false),
            (
                OldMachineTerm::PureFunctionApplication {
                    name: "integer_source".into(),
                    // A typed `int32` argument: C call arguments have formats.
                    arguments: vec![OldMachineTerm::add(
                        variable.clone(),
                        OldMachineTerm::constant(1),
                    )],
                },
                false,
            ),
            (
                OldMachineTerm::If {
                    condition: crate::kernel::StoredConditionTerm::variable(Variable(999987)),
                    then_term: Box::new(variable.clone()),
                    else_term: Box::new(OldMachineTerm::constant(0)),
                },
                true,
            ),
            (
                OldMachineTerm::RangeFold {
                    start: Box::new(OldMachineTerm::constant(0)),
                    end: Box::new(variable.clone()),
                    initial: Box::new(OldMachineTerm::constant(0)),
                    accumulator: Variable(999988),
                    item: Variable(999989),
                    body: Box::new(variable),
                },
                true,
            ),
        ] {
            let native = OldMachineTerm::opaque_conversion(
                "c_float32_to_int32",
                OldMachineTerm::opaque_conversion("c_int32_to_float32", source),
            );
            let root = crate::kernel::KernelTermImport::default()
                .machine(MachineIntegerType::Int32, &native);
            let exports = crate::kernel::KernelTermExport::machine_export_count();
            for policy in [
                OperandFingerprintPolicy::MemoryBlind,
                OperandFingerprintPolicy::MemoryState(false),
                OperandFingerprintPolicy::MemoryState(true),
            ] {
                assert_eq!(
                    operand_fingerprint(MachineOperandView::Shared(&root), policy),
                    operand_fingerprint(MachineOperandView::Old(&native), policy)
                );
            }
            if !scoped {
                assert_eq!(
                    crate::kernel::KernelTermExport::machine_export_count(),
                    exports
                );
            }
        }
    }

    #[test]
    fn float_conversion_of_a_slice_count_preserves_its_lookup_keys() {
        let _session = crate::kernel::VerificationSession::enter();
        let call = SharedPureApplication::intern_fixture(
            "slice".into(),
            vec![PureFunctionArgument::Value(crate::kernel::int32(
                crate::kernel::StoredMachineTerm::variable(
                    crate::kernel::MachineIntegerType::Int32,
                    Variable(999985),
                ),
            ))],
        );
        let native = OldMachineTerm::opaque_conversion(
            "c_float32_to_int32",
            OldMachineTerm::opaque_conversion(
                "c_uint64_to_float32",
                OldMachineTerm::PureApplicationCount(call),
            ),
        );
        let root = KernelTermImport::default().machine(MachineIntegerType::Int32, &native);
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        for policy in [
            OperandFingerprintPolicy::MemoryBlind,
            OperandFingerprintPolicy::MemoryState(false),
            OperandFingerprintPolicy::MemoryState(true),
        ] {
            assert_eq!(
                operand_fingerprint(MachineOperandView::Shared(&root), policy),
                operand_fingerprint(MachineOperandView::Old(&native), policy)
            );
        }
        let mut keys = BTreeSet::new();
        collect_load_keys(&root, &mut keys);
        assert!(keys.is_empty());
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
    }

    #[test]
    fn conversion_load_keys_do_not_build_a_native_float_read() {
        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::at(&crate::kernel::intern_memory(SymbolicMemory::new()));
        for (format, name) in [
            (KernelFloatType::Float32, "c_float32_to_int32"),
            (KernelFloatType::Float64, "c_float64_to_int32"),
        ] {
            let pointer = Address::symbolic(Variable(999978));
            let native = OldMachineTerm::opaque_conversion(
                name,
                OldMachineTerm::read_named(point.clone(), Box::new(pointer), format.load_kind()),
            );
            let root = KernelTermImport::default().machine(MachineIntegerType::Int32, &native);
            let KernelTermNode::FloatConvert { operand, .. } = root.node() else {
                panic!("float conversion");
            };
            let mut expected = BTreeSet::new();
            collect_bitvector_memory_load_keys(&native, &mut expected);
            let mut actual = BTreeSet::new();
            collect_load_keys(&root, &mut actual);
            assert_eq!(actual, expected);
            assert_eq!(actual.len(), 1);
            assert!(!operand.has_cached_native_argument());
        }
    }

    #[test]
    fn stored_overflow_load_keys_follow_written_operand_policy() {
        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::at(&crate::kernel::intern_memory(SymbolicMemory::new()));
        let float_read = OldMachineTerm::opaque_conversion(
            "c_float32_to_int32",
            OldMachineTerm::read_named(
                point.clone(),
                Box::new(Address::symbolic(Variable(999976))),
                LoadKind::Float32,
            ),
        );
        let integer_read = OldMachineTerm::read_named(
            point,
            Box::new(Address::symbolic(Variable(999977))),
            LoadKind::Int32,
        );
        let operands = [&float_read, &integer_read];
        let condition = StoredConditionTerm::written_overflow(
            MachineIntegerType::Int32,
            OverflowOperation::Add,
            operands.map(MachineOperandView::Old),
        );
        let mut expected = BTreeSet::new();
        for operand in operands {
            collect_bitvector_memory_load_keys(operand, &mut expected);
        }
        let mut actual = BTreeSet::new();
        collect_stored_condition_memory_load_keys(&condition, &mut actual);
        assert_eq!(actual, expected);
        assert_eq!(actual.len(), 1);
    }

    #[test]
    fn conversion_index_fingerprints_and_load_keys_match_native_policies() {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::symbolic(Variable(999979));
        let mut policies = Vec::new();
        for memory in [
            SymbolicMemory::new(),
            SymbolicMemory::new().with_block("different", 4),
        ] {
            let source = crate::kernel::KernelFloatType::Float32.written_binary(
                crate::kernel::FloatBinaryOperator::Add,
                [
                    &OldMachineTerm::read_named(
                        ProgramPoint::at(&(crate::kernel::intern_memory(memory))),
                        Box::new(pointer.clone()),
                        LoadKind::Float32,
                    ),
                    &OldMachineTerm::var(Variable(999980)),
                ],
            );
            let native = OldMachineTerm::opaque_conversion("c_float32_to_int32", source);
            let root = crate::kernel::KernelTermImport::default()
                .machine(MachineIntegerType::Int32, &native);
            for policy in [
                OperandFingerprintPolicy::MemoryBlind,
                OperandFingerprintPolicy::MemoryState(false),
                OperandFingerprintPolicy::MemoryState(true),
            ] {
                assert_eq!(
                    operand_fingerprint(MachineOperandView::Shared(&root), policy),
                    operand_fingerprint(MachineOperandView::Old(&native), policy)
                );
            }
            policies.push((
                operand_fingerprint(
                    MachineOperandView::Shared(&root),
                    OperandFingerprintPolicy::MemoryBlind,
                ),
                operand_fingerprint(
                    MachineOperandView::Shared(&root),
                    OperandFingerprintPolicy::MemoryState(false),
                ),
            ));
            let mut expected = BTreeSet::new();
            collect_bitvector_memory_load_keys(&native, &mut expected);
            let mut actual = BTreeSet::new();
            collect_scoped_leaf_memory_load_keys(MachineOperandView::Shared(&root), &mut actual);
            assert!(!expected.is_empty());
            assert_eq!(actual, expected);
        }
        assert_eq!(policies[0].0, policies[1].0);
        assert_ne!(policies[0].1, policies[1].1);
    }
}

#[cfg(test)]
mod float_call_tests {
    use super::*;
    #[test]
    fn float_call_index_fingerprints_and_load_policies_match_native() {
        let _session = crate::kernel::VerificationSession::enter();
        let native = OldMachineTerm::opaque_conversion(
            "c_float32_to_int32",
            OldMachineTerm::ClickFunctionApplication {
                name: "float_index".into(),
                arguments: vec![PureFunctionArgument::Value(crate::kernel::float32(
                    Variable(1008209),
                ))],
                declared: crate::kernel::DeclaredResultType::int32(),
            },
        );
        let root =
            crate::kernel::KernelTermImport::default().machine(MachineIntegerType::Int32, &native);
        for policy in [
            OperandFingerprintPolicy::MemoryBlind,
            OperandFingerprintPolicy::MemoryState(false),
            OperandFingerprintPolicy::MemoryState(true),
        ] {
            assert_eq!(
                operand_fingerprint(MachineOperandView::Shared(&root), policy),
                operand_fingerprint(MachineOperandView::Old(&native), policy)
            );
        }
        let mut actual = BTreeSet::new();
        collect_load_keys(&root, &mut actual);
        let mut expected = BTreeSet::new();
        collect_bitvector_memory_load_keys(&native, &mut expected);
        assert_eq!(actual, expected);
    }
}

#[cfg(test)]
mod float_call_identity_tests {
    use super::*;
    #[test]
    fn float_call_fingerprints_are_session_independent_and_keep_argument_operators() {
        let native = |operator| {
            OldMachineTerm::opaque_conversion(
                "c_float32_to_int32",
                OldMachineTerm::ClickFunctionApplication {
                    name: "float_identity".into(),
                    arguments: vec![PureFunctionArgument::Value(crate::kernel::float32(
                        crate::kernel::KernelTerm::float_binary(
                            crate::kernel::KernelFloatType::Float32,
                            operator,
                            [
                                crate::kernel::KernelTerm::variable(
                                    crate::kernel::KernelType::Program(
                                        crate::kernel::KernelFloatType::Float32.program_type(),
                                    ),
                                    Variable(1008213),
                                ),
                                crate::kernel::KernelTerm::variable(
                                    crate::kernel::KernelType::Program(
                                        crate::kernel::KernelFloatType::Float32.program_type(),
                                    ),
                                    Variable(1008214),
                                ),
                            ],
                        )
                        .unwrap(),
                    ))],
                    declared: crate::kernel::DeclaredResultType::int32(),
                },
            )
        };
        let mut sessions = Vec::new();
        for _ in 0..2 {
            let _session = crate::kernel::VerificationSession::enter();
            let mut hashes = Vec::new();
            for operator in [
                crate::kernel::FloatBinaryOperator::Add,
                crate::kernel::FloatBinaryOperator::Multiply,
            ] {
                let source = native(operator);
                let root = crate::kernel::KernelTermImport::default()
                    .machine(MachineIntegerType::Int32, &source);
                let exports = crate::kernel::KernelTermExport::float_export_count();
                for policy in [
                    OperandFingerprintPolicy::MemoryBlind,
                    OperandFingerprintPolicy::MemoryState(false),
                ] {
                    let hash = operand_fingerprint(MachineOperandView::Shared(&root), policy);
                    assert_eq!(
                        hash,
                        operand_fingerprint(MachineOperandView::Old(&source), policy)
                    );
                    hashes.push(hash);
                }
                assert_eq!(
                    crate::kernel::KernelTermExport::float_export_count(),
                    exports
                );
            }
            assert_ne!(hashes[0], hashes[2]);
            assert_ne!(hashes[1], hashes[3]);
            sessions.push(hashes);
        }
        assert_eq!(sessions[0], sessions[1]);
    }
}
