//! Numeric identity of retained machine observations. Producers keep their
//! original spelling while each leaf uses its shared observation key.
use super::*;
use crate::kernel::{KernelAddressOffset, SharedAddressOffset};

thread_local! {
    static OFFSET_ROOTS: std::cell::RefCell<HashMap<SharedAddressOffset, SharedAddressOffset>> = Default::default();
    static ROOTS: std::cell::RefCell<crate::id_hash::U64Map<KernelTerm>> = Default::default();
    // The global interner holds weak references. Keep one strong reference
    // to each observed arithmetic identity until this session ends.
    static ARITHMETIC: std::cell::RefCell<crate::id_hash::U64Map<SharedMachineIntegerTerm>> = Default::default();
}
pub(super) fn retain_arithmetic(observation: &SharedMachineIntegerTerm) {
    ARITHMETIC.with(|memo| {
        memo.borrow_mut()
            .entry(observation.id())
            .or_insert_with(|| observation.clone());
    });
}

pub(super) fn clear() {
    ARITHMETIC.with(|memo| memo.borrow_mut().clear());
    ROOTS.with(|roots| roots.borrow_mut().clear());
    OFFSET_ROOTS.with(|roots| roots.borrow_mut().clear());
}

fn machine_source(term: &KernelTerm) -> Option<&KernelTerm> {
    let KernelType::Program(ty) = term.ty() else {
        return None;
    };
    MachineIntegerType::from_program_type(*ty)?;
    match term.node() {
        KernelTermNode::MachineObservationInput { observation, .. } => {
            Some(observation.written_producer())
        }
        KernelTermNode::ImportedScalar(_) | KernelTermNode::WrittenMachine(_) => Some(term),
        _ => None,
    }
}

fn normalize_slot(format: MachineIntegerType, slot: &WrittenWordSlot) -> Option<KernelTerm> {
    use crate::kernel::execution_value::WrittenOperandLeaf;
    use WrittenWordSlot as Slot;

    let root = match slot {
        Slot::Produced(value)
            if let KernelTermNode::ApplicationCount(count) = value.operand_root().node() =>
        {
            return Some(KernelTerm::count_for_observation(
                format,
                &count.application,
                true,
            ));
        }
        Slot::MixedCall(call) => {
            let observation =
                SharedMachineIntegerTerm::from_click_application(format, call.application());
            return Some(
                observation
                    .identity_root()
                    .expect("a Click call is its root")
                    .clone(),
            );
        }
        Slot::Address(address, class, _) => {
            let identity =
                SharedMachineIntegerTerm::address_identity(format, address.shared(), class);
            return Some(KernelTerm::machine_observation_leaf(format, identity));
        }
        // A UInt64 leaf already denotes its own observation, even when its
        // written variable also names a load.
        Slot::Leaf(..) if format == MachineIntegerType::UInt64 => return Some(slot.opened(format)),
        Slot::Leaf(WrittenOperandLeaf::Variable(binding), ..)
            if crate::kernel::eval::is_load_variable(binding.variable()) =>
        {
            crate::kernel::eval::registered_scalar_read_term(binding.variable(), format)
                .unwrap_or_else(|| slot.opened(format))
        }
        slot if slot.is_float_expression() => slot.opened(format),
        Slot::Leaf(..) | Slot::IntegerConversion(..) | Slot::BoolCast(..) => slot.opened(format),
        _ => return None,
    };
    let identity = SharedMachineIntegerTerm::opaque_identity(format, root);
    Some(KernelTerm::machine_observation_leaf(format, identity))
}

/// Normalize the selected operator and its children in the same worklist
/// as a directly supplied expression. A fold is an opaque input here.
fn retained_operation(term: &KernelTerm, format: MachineIntegerType) -> Option<KernelTerm> {
    let source = machine_source(term)?;
    let root = match source.node().written_word_slot() {
        Some(WrittenWordSlot::Produced(value)) => value.operand_root(),

        Some(WrittenWordSlot::Read(read, _)) => return Some(read.producer(format)),
        _ => source,
    };
    match root.node() {
        KernelTermNode::MemoryLoad { .. } => Some(root.with_machine_observation_type(format)),
        KernelTermNode::MachineBinary { .. }
        | KernelTermNode::MachineUnary { .. }
        | KernelTermNode::MachineCast { .. }
        | KernelTermNode::If { .. }
        | KernelTermNode::Match(_) => {
            Some(KernelTermImport::default().retained_operator_input(root, format))
        }
        _ => None,
    }
}

/// Remaining opaque operands include unsized word calls and folds. Retain
/// the supplied spelling while computing the numeric identity separately.
fn opaque_input(source: &KernelTerm, format: MachineIntegerType) -> KernelTerm {
    let producer = source.written_machine_producer();
    match producer.node() {
        KernelTermNode::ApplicationCount(count) => {
            return KernelTerm::count_for_observation(format, &count.application, true);
        }
        KernelTermNode::IntegerAddress {
            address,
            object_class,
            ..
        } => {
            let class = AddressObjectClass::new(object_class.clone());
            let identity = SharedMachineIntegerTerm::address_identity(format, address, &class);
            return KernelTerm::machine_observation_leaf(format, identity);
        }
        KernelTermNode::Call { .. }
            if let Some(application) = producer.captured_machine_application() =>
        {
            return SharedMachineIntegerTerm::application_observation(format, application);
        }
        _ => {}
    }
    let root = KernelTermImport::default().retained_operator_input(source, format);
    let identity = SharedMachineIntegerTerm::opaque_identity(format, root);
    KernelTerm::machine_observation_leaf(format, identity)
}

/// The cell and version determine a numeric read. Its producer still owns
/// the selected point and the block's written spelling.
pub(super) fn read(
    ty: KernelType,
    point: &ProgramPoint,
    address: &crate::kernel::SharedAddress,
    kind: LoadKind,
) -> KernelTerm {
    KernelTerm::intern(
        ty,
        KernelTermNode::MemoryLoad {
            point: point.clone(),
            address: address.clone(),
            kind,
            block_payload: None,
            written_point: false,
        },
    )
}

pub(in crate::kernel::primitives) fn normalize(root: &KernelTerm) -> KernelTerm {
    if !root.has_opaque_observation_boundary() {
        return root.clone();
    }
    ROOTS.with(|roots| {
        // Key construction may observe a nested call argument recursively.
        // Keep every cache borrow inside its lookup/update, never across the
        // interner or a child reconstruction callback.
        let get = |term: &KernelTerm| roots.borrow()[&term.id()].clone();
        let mut pending = vec![(root.clone(), false)];
        let mut expanded = HashMap::new();
        while let Some((term, finish)) = pending.pop() {
            if roots.borrow().contains_key(&term.id()) {
                continue;
            }
            crate::instrumentation::record_deterministic_work(1);
            if !term.has_opaque_observation_boundary() {
                roots.borrow_mut().insert(term.id(), term);
                continue;
            }
            let format = match term.ty() {
                KernelType::Program(ty) => {
                    MachineIntegerType::from_program_type(*ty).unwrap_or(MachineIntegerType::UInt8)
                }
                _ => MachineIntegerType::UInt8,
            };
            if let KernelTermNode::MachineObservationInput { observation, .. } = term.node()
                && let Some(application) = observation.captured_machine_application()
            {
                let normalized = SharedMachineIntegerTerm::application_observation(format, application);
                roots.borrow_mut().insert(term.id(), normalized);
                continue;
            }
            if let KernelType::Program(ty) = term.ty()
                && let Some(carrier) = MachineIntegerType::from_program_type(*ty)
                && let Some(slot) = term.node().written_word_slot()
                && let Some(normalized) = normalize_slot(carrier, slot)
            {
                roots.borrow_mut().insert(term.id(), normalized);
                continue;
            }
            if let Some(observation) =
                SharedMachineIntegerTerm::written_call_identity(format, &term)
            {
                let normalized = KernelTerm::machine_observation_leaf(format, observation);
                roots.borrow_mut().insert(term.id(), normalized);
                continue;
            }
            if !finish {
                let retained = term.written_machine_slot().and_then(|slot| {
                    match slot.program_type() {
                        ProgramType::Int8 | ProgramType::UInt8 | ProgramType::Int16 | ProgramType::UInt16 => {
                            slot.root().cloned()
                        }
                        _ => slot.retained_uint64_operand(),
                    }
                });
                let read = || {
                    let crate::kernel::IntegerReadForm::Slot(read, _) =
                        term.integer_read_form()?
                    else {
                        return None;
                    };
                    let (point, address, kind) = read.written_read_parts();
                    KernelTerm::scalar_read_descriptor(format, point, address, kind)
                };
                if let Some(replacement) = retained.or_else(read).or_else(|| retained_operation(&term, format))
                    && replacement != term
                {
                    // Normalize the numeric observation while leaving the written
                    // slot and its selected point on the original producer.
                    expanded.insert(term.id(), replacement.clone());
                    pending.push((term, true));
                    pending.push((replacement, false));
                    continue;
                }
            }
            if let Some(replacement) = expanded.remove(&term.id()) {
                let normalized = get(&replacement);
                roots.borrow_mut().insert(term.id(), normalized);
                continue;
            }
            let children = match term.node() {
                KernelTermNode::Match(matched) => matched
                    .arguments
                    .iter()
                    .chain(matched.arms.iter().flat_map(|arm| arm.bindings.iter()))
                    .cloned()
                    .collect(),
                KernelTermNode::Fold(fold) => fold.arguments.to_vec(),
                KernelTermNode::MachineBinary { arguments, .. }
                | KernelTermNode::FloatBinary { arguments, .. }
                | KernelTermNode::FloatIdentity { arguments, .. }
            | KernelTermNode::FloatCompare { arguments, .. }
                | KernelTermNode::BoolOverflow { arguments, .. }
                | KernelTermNode::BoolCompare { arguments, .. }
                | KernelTermNode::IntegerCompare { arguments, .. }
                | KernelTermNode::AlgebraicEqual { arguments }
                | KernelTermNode::BoolEqual { arguments } => arguments.to_vec(),
                KernelTermNode::If { arguments } => {
                    arguments.to_vec()
                }
                KernelTermNode::IntegerOperation { arguments, .. } => arguments.clone(),
                KernelTermNode::Constructor(constructor) => constructor.fields.clone(),
                KernelTermNode::AlgebraicCall(call) => call.arguments.clone(),
                KernelTermNode::FloatCall(call) => call.arguments.clone(),
                KernelTermNode::MachineWordCall { arguments, .. } | KernelTermNode::Call { arguments, .. } => arguments.clone(),
                KernelTermNode::FloatClassify { operand, .. } | KernelTermNode::FloatConvert { operand, .. } | KernelTermNode::FloatNegate { operand } | KernelTermNode::BoolCast { operand, .. }
                | KernelTermNode::ProgramParameter { operand }
                | KernelTermNode::MachineObservation { operand, .. }
                | KernelTermNode::MachineUnary { operand, .. }
                | KernelTermNode::MachineCast { operand, .. } => vec![operand.clone()],
                _ => Vec::new(),
            };
            if !finish && !children.is_empty() {
                pending.push((term, true));
                pending.extend(children.into_iter().rev().map(|child| (child, false)));
                continue;
            }
            let normalized = match term.node() {
                KernelTermNode::Match(matched) => {
                    let mut matched = matched.clone();
                    matched.arguments = matched.arguments.iter().map(&get).collect();
                    for arm in &mut matched.arms {
                        arm.bindings = arm.bindings.iter().map(&get).collect();
                        arm.binding_names = BindingNames::default();
                    }
                    let root = matched.into_term();
                    if matches!(term.ty(), KernelType::Program(ty) if MachineIntegerType::from_program_type(*ty).is_some()) {
                        root.with_machine_observation_type(format)
                    } else { root }
                }
                KernelTermNode::Fold(fold) => KernelFold {
                    index: fold.index,
                    accumulator: fold.accumulator,
                    item: fold.item,
                    arguments: fold.arguments.each_ref().map(&get),
                    names: fold.names.clone(),
                }
                .into_term()
                .with_machine_observation_type(format),
                KernelTermNode::ApplicationCount(count) => {
                    KernelTerm::count_for_observation(format, &count.application, true)
                }
                KernelTermNode::IntegerAddress { address, object_class, .. } => {
                    let class = AddressObjectClass::new(object_class.clone());
                    let identity = SharedMachineIntegerTerm::address_identity(format, address, &class);
                    KernelTerm::machine_observation_leaf(format, identity)
                }
                _ if let Some(source) = machine_source(&term) => opaque_input(source, format),
                KernelTermNode::ImportedScalar(input) => term.observe_imported_scalar(input),
                KernelTermNode::NativeDescriptor(_) | KernelTermNode::CallArgument(_) => {
                    KernelTerm::observe_written_argument(&term)
                }
                KernelTermNode::Pointer(_)
                | KernelTermNode::PointerRead { .. }
                | KernelTermNode::PointerArithmetic { .. }
                | KernelTermNode::PointerCall { .. }
                | KernelTermNode::ArrayReference { .. } => {
                    KernelTerm::observe_pointer_argument(&term)
                }
                KernelTermNode::If { arguments } => KernelTerm::written_conditional(arguments.each_ref().map(&get)).expect("type-preserving conditional"),
                KernelTermNode::AlgebraicCall(call) => {
                    let mut call = call.clone();
                    call.arguments = call.arguments.iter().map(&get).collect();
                    call.into_term()
                }
                KernelTermNode::ProgramParameter { operand } => KernelTerm::program_parameter(get(operand)),
                KernelTermNode::FloatCall(call) => {
                    let mut call = call.clone();
                    call.arguments = call.arguments.iter().map(&get).collect();
                    call.into_term()
                }
                KernelTermNode::Constructor(constructor) => {
                    let mut constructor = constructor.clone();
                    constructor.fields =
                        constructor.fields.iter().map(&get).collect();
                    constructor.into_term()
                }
                KernelTermNode::BoolCast {
                    destination,
                    operand,
                } => KernelTerm::bool_cast(*destination, get(operand))
                    .expect("Boolean conversion")
                    .with_machine_observation_type(format),
                KernelTermNode::FloatConvert { source, destination, operand } => {
                    KernelTerm::intern(term.ty().clone(), KernelTermNode::FloatConvert { source: *source, destination: *destination, operand: get(operand) })
                }
                KernelTermNode::FloatNegate { operand } => {
                    KernelTerm::intern(term.ty().clone(), KernelTermNode::FloatNegate { operand: get(operand) })
                }
                KernelTermNode::FloatBinary { operator, arguments } => {
                    KernelTerm::intern(term.ty().clone(), KernelTermNode::FloatBinary { operator: *operator, arguments: arguments.each_ref().map(&get) })
                }
                KernelTermNode::MemoryLoad {point, address, kind, written_point: true, ..} => {
                    read(term.ty().clone(), point, address, *kind)
                }
                KernelTermNode::FloatRead(read) => {
                    let (_, address) = read.parts();
                    KernelTerm::intern(term.ty().clone(), KernelTermNode::FloatRead(read.observe(
                        crate::kernel::SharedAddress::new(address.block().observation(), normalize_offset(address.offset())),
                    )))
                }
                KernelTermNode::AlgebraicRead(read) => {
                    let (_, address) = read.parts();
                    KernelTerm::intern(term.ty().clone(), KernelTermNode::AlgebraicRead(read.observe(
                        crate::kernel::SharedAddress::new(address.block().observation(), normalize_offset(address.offset())),
                    )))
                }
                KernelTermNode::PointerEqual(pair) => KernelTerm::intern(
                    KernelType::Bool,
                    KernelTermNode::PointerEqual(pair.observe(
                        |address| {
                            crate::kernel::SharedAddress::new(
                                address.block().observation(),
                                normalize_offset(address.offset()),
                            )
                        },
                        normalize,
                    )),
                ),
                KernelTermNode::AddressEqual { arguments, .. } => {
                    let arguments = arguments.each_ref().map(|address| {
                        crate::kernel::SharedAddress::new(
                            address.block().observation(),
                            normalize_offset(address.offset()),
                        )
                    });
                    KernelTerm::intern(KernelType::Bool, KernelTermNode::AddressEqual {
                        arguments,
                        block_payloads: [None; 2],
                    })
                }
                KernelTermNode::AddressOffsetEqual { arguments } => {
                    KernelTerm::address_offset_equal_raw(arguments.each_ref().map(normalize_offset))
                }
                KernelTermNode::FloatIdentity { format, arguments } =>
                    KernelTerm::float_identity(*format, arguments.each_ref().map(&get)).expect("same float format"),
                KernelTermNode::FloatCompare { format, operator, arguments } => KernelTerm::intern(
                    KernelType::Bool,
                    KernelTermNode::FloatCompare { format: *format, operator: *operator, arguments: arguments.each_ref().map(&get) },
                ),
                KernelTermNode::FloatClassify { format, classification, operand } => KernelTerm::intern(
                    KernelType::Bool,
                    KernelTermNode::FloatClassify { format: *format, classification: *classification, operand: get(operand) },
                ),
                KernelTermNode::AlgebraicEqual { arguments } => {
                    KernelTerm::algebraic_equal_raw(arguments.each_ref().map(&get))
                }
                KernelTermNode::IntegerCompare {
                    operator,
                    arguments,
                } => KernelTerm::intern(
                    KernelType::Bool,
                    KernelTermNode::IntegerCompare {
                        operator: *operator,
                        arguments: arguments.each_ref().map(&get),
                    },
                ),
                KernelTermNode::IntegerOperation {
                    operator,
                    arguments,
                } => KernelTerm::intern(
                    KernelType::Integer,
                    KernelTermNode::IntegerOperation {
                        operator: *operator,
                        arguments: arguments.iter().map(&get).collect(),
                    },
                ),
                KernelTermNode::MachineObservation { format, operand } => KernelTerm::intern(
                    KernelType::Integer,
                    KernelTermNode::MachineObservation {
                        format: *format,
                        operand: get(operand),
                    },
                ),
                KernelTermNode::BoolEqual { arguments } => KernelTerm::intern(
                    KernelType::Bool,
                    KernelTermNode::BoolEqual {
                        arguments: arguments.each_ref().map(&get),
                    },
                ),
                KernelTermNode::BoolOverflow {
                    format,
                    operation,
                    arguments,
                } => KernelTerm::boolean_overflow_raw(
                    *format,
                    *operation,
                    arguments.each_ref().map(&get),
                ),
                KernelTermNode::BoolCompare {
                    format,
                    relation,
                    arguments,
                } => KernelTerm::intern(
                    KernelType::Bool,
                    KernelTermNode::BoolCompare {
                        format: *format,
                        relation: *relation,
                        arguments: arguments.each_ref().map(&get),
                    },
                ),
                KernelTermNode::MachineWordCall { name, arguments } => KernelTerm::machine_word_call(format, name.clone(), arguments.iter().map(&get).collect()),
                // A Click call root is keyed by its application identity:
                // every spelling of the call (another selected read of an
                // equal argument) observes as the root that identity holds.
                // That root is its own observation, so a re-import of the
                // observed term spells the same call again.
                KernelTermNode::Call { .. }
                    if term.ty() != &KernelType::Bool
                        && term.call_application_identity().is_some()
                        && !term.mentions_binder() =>
                {
                    let KernelType::Program(ty) = term.ty() else {
                        unreachable!("a Click call root has a program type")
                    };
                    let ty = MachineIntegerType::from_program_type(*ty)
                        .expect("a Click call root has a machine integer type");
                    SharedMachineIntegerTerm::from_shared(ty, term.clone())
                        .and_then(|call| call.identity_root().cloned())
                        .expect("a Click call root is its identity's root")
                        .with_machine_observation_type(format)
                }
                KernelTermNode::Call { name, arguments } if term.ty() == &KernelType::Bool => {
                    KernelTerm::intern(
                        KernelType::Bool,
                        KernelTermNode::Call {
                            name: name.clone(),
                            arguments: arguments.iter().map(&get).collect(),
                        },
                    )
                }
                KernelTermNode::MachineBinary {
                    format: operation_format,
                    operator,
                    arguments,
                } => KernelTerm::machine_binary_shared_as(
                    format,
                    *operation_format,
                    *operator,
                    [get(&arguments[0]), get(&arguments[1])],
                ),
                KernelTermNode::MachineUnary {
                    format: operation_format,
                    operator,
                    operand,
                } => KernelTerm::machine_unary_shared(*operation_format, *operator, get(operand))
                    .with_machine_observation_type(format),
                KernelTermNode::MachineCast {
                    encoding,
                    source,
                    destination,
                    operand,
                } => {
                    KernelTerm::machine_cast_shared(*encoding, *source, *destination, get(operand))
                        .with_machine_observation_type(format)
                }
                _ => term.clone(),
            };
            roots.borrow_mut().insert(term.id(), normalized);
        }
        get(root)
    })
}

// The same immutable observation normalization memo extends to address
// components. Do not rewalk an old offset prefix for every new guard root.
// As with ROOTS, end each borrow before normalizing a nested numeric child.
fn normalize_offset(root: &SharedAddressOffset) -> SharedAddressOffset {
    OFFSET_ROOTS.with(|roots| {
        let get = |root: &SharedAddressOffset| roots.borrow()[root].clone();
        let mut pending = vec![(root, false)];
        while let Some((offset, finish)) = pending.pop() {
            if roots.borrow().contains_key(offset) {
                continue;
            }
            crate::instrumentation::record_deterministic_work(1);
            let node = match offset.node() {
                KernelAddressOffset::Add([a, b]) => {
                    if !finish {
                        pending.extend([(offset, true), (b, false), (a, false)]);
                        continue;
                    }
                    KernelAddressOffset::Add([get(a), get(b)])
                }
                KernelAddressOffset::Int32Scaled { value, byte_width } => {
                    KernelAddressOffset::Int32Scaled {
                        value: normalize(value),
                        byte_width: *byte_width,
                    }
                }
                KernelAddressOffset::Int64Scaled {
                    value,
                    byte_width,
                    unsigned,
                } => KernelAddressOffset::Int64Scaled {
                    value: normalize(value),
                    byte_width: *byte_width,
                    unsigned: *unsigned,
                },
                node => node.clone(),
            };
            roots.borrow_mut().insert(
                offset.clone(),
                node.into_shared().expect("normalized offset types"),
            );
        }
        get(root)
    })
}

#[cfg(test)]
mod recursive_call_tests {
    use super::*;
    use crate::kernel::test_terms as t;

    #[test]
    fn scalar_slot_observations_keep_the_written_input_cold() {
        let _session = crate::kernel::VerificationSession::enter();
        let exports = KernelTermExport::machine_export_count();
        let ty = MachineIntegerType::Int32;
        let integer = KernelTerm::variable(KernelType::Integer, Variable(995_014));
        let guard = KernelTerm::variable(KernelType::Bool, Variable(995_015));
        for producer in [
            t::int32_var(Variable(995_016)),
            t::int32_literal(17),
            KernelTerm::integer_to_machine(ty, integer).unwrap(),
            KernelTerm::bool_cast(ty, guard).unwrap(),
        ] {
            let held = t::written_slot(ty, producer.clone());
            let result = normalize(&held);
            let KernelTermNode::MachineObservationInput {
                format,
                observation,
                exact,
            } = result.node()
            else {
                panic!("expected an opaque machine observation");
            };
            assert_eq!(*format, ty);
            assert!(!*exact);
            assert_eq!(observation.producer(), &producer);
            assert_eq!(normalize(&held), result);
            match held.node().written_word_slot().unwrap() {
                WrittenWordSlot::Leaf(_, output) => assert!(output.get().is_none()),
                WrittenWordSlot::IntegerConversion(_, _, root)
                | WrittenWordSlot::BoolCast(_, _, root) => assert!(root.get().is_none()),
                _ => panic!("expected an integer or conversion slot"),
            }
        }

        let address = t::integer_address(&Address::symbolic(Variable(995_017)));
        // A wide address slot is consumed by the numeric address constructor.
        // Inspect the borrowed input before giving it to that constructor.
        let format = MachineIntegerType::UInt64;
        let slot = WrittenWordSlot::rewritten_argument(address.clone()).unwrap();
        assert_eq!(normalize_slot(format, &slot).unwrap(), normalize(&address));
        let WrittenWordSlot::Address(_, _, output) = &slot else {
            panic!("expected a numeric address");
        };
        assert!(output.get().is_none());
        assert_eq!(KernelTerm::from_written_word_slot(format, slot), address);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn observation_normalizes_stored_operations_without_exporting_their_sources() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let var = t::int32_variable(995_017);
        let sum = t::int32_add(var.clone(), t::int32_literal(8));
        let inverse = KernelTerm::machine_unary_shared(ty, MachineUnaryOp::BitwiseNot, sum.clone());
        let cast = KernelTerm::fixture_written_cast(ty, MachineIntegerType::UInt64, var.clone());
        let choice = KernelTerm::fixture_written_choice(
            ty,
            StoredConditionTerm::variable(Variable(995_018)),
            [var, t::int32_literal(3)],
        );
        let exports = KernelTermExport::machine_export_count();
        for producer in [sum, inverse] {
            let held = t::written_slot(ty, producer.clone());
            assert_eq!(normalize(&held), normalize(&producer));
            assert_eq!(normalize(&held), producer);
        }
        for (format, expected) in [(MachineIntegerType::UInt64, cast), (ty, choice)] {
            let held = t::written_slot(format, expected.clone());
            assert_ne!(held, expected);
            assert_eq!(normalize(&held), normalize(&expected));
            assert!(!held.has_exported_machine_leaf());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn opaque_wide_call_observations_leave_unsized_word_arguments_attached() {
        use MachineIntegerType::{Int64, UInt64, UInt128};
        let _session = crate::kernel::VerificationSession::enter();
        let exports = KernelTermExport::machine_export_count();
        for format in [Int64, UInt64, UInt128] {
            let call = |id| {
                KernelTerm::written_word_call(
                    format,
                    "opaque_wide".into(),
                    [WrittenWordSlot::rewritten_argument(t::int32_variable(id)).unwrap()],
                )
            };
            let a = call(995_019);
            let b = call(995_020);
            let value = normalize(&a);
            assert_eq!(value, normalize(&call(995_019)));
            assert_ne!(value, normalize(&b));
            let KernelTermNode::MachineObservationInput {
                format: observed,
                observation,
                ..
            } = value.node()
            else {
                panic!("expected a wide call observation")
            };
            assert_eq!(*observed, format);
            let (name, [WrittenWordSlot::Leaf(leaf, output)]) =
                observation.written_call_parts().unwrap()
            else {
                panic!("missing unsized call argument");
            };
            assert_eq!(name, "opaque_wide");
            assert_eq!(leaf.argument().0, None);
            assert_eq!(leaf.argument().1.variable(), Some(&Variable(995_019)));
            assert!(output.get().is_none());
            assert!(!a.node().written_call_has_native_output());
            assert!(!b.node().written_call_has_native_output());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn mathematical_guards_normalize_nested_call_argument_carriers() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let exports = KernelTermExport::machine_export_count();
        let shared = t::shared_machine(format, t::int32_literal(7));
        let call = |argument| {
            t::written_mixed_slots(
                format,
                "math_guard_length",
                vec![argument],
                crate::kernel::DeclaredResultType::int32(),
            )
        };
        let boxed = |bits| {
            crate::kernel::ApplicationSlot::scalar_fixture(ProgramValue::UInt64(
                t::retained_uint64(t::int32_literal(bits)),
            ))
        };
        let native = call(boxed(7));
        let retained = call(crate::kernel::ApplicationSlot::new(
            PureFunctionArgument::from(shared),
        ));
        let guard = |call: &KernelTerm| {
            let observation = KernelTerm::intern(
                KernelType::Integer,
                KernelTermNode::MachineObservation {
                    format,
                    operand: call.clone(),
                },
            );
            let difference = KernelTerm::integer_operation(
                KernelIntegerOperator::Subtract,
                vec![observation, KernelTerm::integer_literal(3.into())],
            )
            .unwrap();
            KernelTerm::intern(
                KernelType::Bool,
                KernelTermNode::IntegerCompare {
                    operator: IntegerComparisonOperator::LessThan,
                    arguments: [KernelTerm::integer_literal(1.into()), difference],
                },
            )
        };
        let native_guard = guard(&native);
        let shared_guard = guard(&retained);
        let written_call = |guard: &KernelTerm| {
            let KernelTermNode::IntegerCompare {
                operator: IntegerComparisonOperator::LessThan,
                arguments: [_, difference],
            } = guard.node()
            else {
                panic!("expected the written mathematical comparison");
            };
            let KernelTermNode::IntegerOperation {
                operator: KernelIntegerOperator::Subtract,
                arguments,
            } = difference.node()
            else {
                panic!("expected the written subtraction");
            };
            let KernelTermNode::MachineObservation { operand, .. } = arguments[0].node() else {
                panic!("expected the written call observation");
            };
            let call = operand
                .node()
                .written_word_mixed_call()
                .expect("the original mixed call");
            assert!(!call.has_native_output());
            let ("math_guard_length", [argument]) = call.parts() else {
                panic!("one argument");
            };
            match argument {
                ApplicationSlot::Scalar { output, .. } => {
                    assert!(output.get().is_none());
                    false
                }
                ApplicationSlot::Input(PureFunctionArgument::SharedMachine(_)) => true,
                _ => panic!("unexpected carrier"),
            }
        };
        assert!(!written_call(&native_guard));
        assert!(written_call(&shared_guard));
        assert_eq!(normalize(&native_guard), normalize(&shared_guard));
        let conditional = |guard| {
            KernelTerm::machine_if_shared(
                format,
                [
                    guard,
                    t::int32_literal(48).with_machine_observation_type(format),
                    t::int32_literal(49).with_machine_observation_type(format),
                ],
            )
        };
        let a = SharedMachineIntegerTerm::observe_shared(format, conditional(native_guard.clone()))
            .unwrap();
        let b = SharedMachineIntegerTerm::observe_shared(format, conditional(shared_guard.clone()))
            .unwrap();
        assert_eq!(a, b);
        assert!(!written_call(&native_guard));
        assert!(written_call(&shared_guard));
        let different = guard(&call(boxed(8)));
        assert_ne!(normalize(&native_guard), normalize(&different));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn observation_identity_allows_nested_shared_opaque_call_arguments() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let exports = KernelTermExport::machine_export_count();
        let inner = SharedPureApplication::intern_fixture("opaque_nested_argument".into(), vec![]);
        let inner_root = KernelTermImport::click_call_root(format, &inner);
        let inner_argument = SharedMachineIntegerTerm::from_shared(format, inner_root).unwrap();
        let outer = SharedPureApplication::intern_fixture(
            "opaque_outer_application".into(),
            vec![PureFunctionArgument::from(inner_argument)],
        );
        let root = KernelTermImport::click_call_root(format, &outer);
        let first = SharedMachineIntegerTerm::observe_shared(format, root.clone()).unwrap();
        let repeated = SharedMachineIntegerTerm::observe_shared(format, root).unwrap();
        assert_eq!(first, repeated);
        let captured = SharedMachineIntegerTerm::from_click_application(format, outer.clone());
        assert_eq!(first, captured);
        assert_eq!(
            captured
                .captured_machine_application()
                .unwrap()
                .payload_id(),
            outer.payload_id()
        );
        assert!(!inner.has_native_call_output());
        assert!(!outer.has_native_call_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn opaque_call_identity_preserves_format_order_and_exact_argument_carriers() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let exports = KernelTermExport::machine_export_count();
        let retained = t::shared_machine(format, t::int32_literal(7));
        let call = |arguments| {
            SharedPureApplication::intern_fixture("exact_call_carriers".into(), arguments)
        };
        let native_argument = PureFunctionArgument::from(ProgramValue::int32_literal(7));
        let shared_argument = PureFunctionArgument::from(retained);
        let marker = PureFunctionArgument::Integer(IntegerTerm::constant(9.into()).into());
        let native = call(vec![native_argument.clone(), marker.clone()]);
        let shared = call(vec![shared_argument.clone(), marker.clone()]);
        let observe = SharedMachineIntegerTerm::from_click_application;
        let a = observe(format, native.clone());
        let b = observe(format, shared.clone());
        assert_eq!(a, b);
        for (actual, written) in [(&a, &native), (&b, &shared)] {
            assert_eq!(
                actual.captured_machine_application().unwrap().payload_id(),
                written.payload_id()
            );
            assert!(!written.has_native_call_output());
            assert!(!written.has_written_scalar_argument_output(0));
        }
        assert_ne!(a, observe(MachineIntegerType::UInt32, native));
        assert_ne!(a, observe(format, call(vec![marker, shared_argument])));
        let different_argument_sort = call(vec![
            PureFunctionArgument::from(ProgramValue::UInt32(t::retained_uint32(t::int32_literal(
                7,
            )))),
            PureFunctionArgument::Integer(IntegerTerm::constant(9.into()).into()),
        ]);
        assert_ne!(a, observe(format, different_argument_sort.clone()));
        assert!(!different_argument_sort.has_written_scalar_argument_output(0));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}
