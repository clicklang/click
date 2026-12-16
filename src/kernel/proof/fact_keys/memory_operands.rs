//! Interned state-blind operand keys. Child keys compare by identity,
//! so shared arithmetic never expands into recursive boxed index keys.
use super::*;
use std::sync::{Mutex, OnceLock};

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
enum Node {
    Load(Box<MemoryErasedAddressKey>, LoadKind),
    Address(Box<MemoryErasedAddressKey>),
    Binary(
        BitvectorBinaryOp,
        MemoryErasedBitvectorKey,
        MemoryErasedBitvectorKey,
    ),
    Unary(BitvectorUnaryOp, MemoryErasedBitvectorKey),
    If(
        Box<MemoryErasedConditionKey>,
        MemoryErasedBitvectorKey,
        MemoryErasedBitvectorKey,
    ),
    Leaf(crate::kernel::WrittenMachineLeaf),
    Exact(crate::kernel::execution_value::storage_keys::ScalarStorageKey),
    ExactOperand(crate::kernel::SharedMachineIntegerTerm),
}

struct Record {
    id: u64,
    fingerprint: u64,
    node: Node,
    checked_match: bool,
}
#[derive(Clone)]
pub(crate) struct MemoryErasedBitvectorKey(Arc<Record>);
impl fmt::Debug for MemoryErasedBitvectorKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("MemoryErasedBitvectorKey")
            .field(&self.0.id)
            .finish()
    }
}
impl PartialEq for MemoryErasedBitvectorKey {
    fn eq(&self, other: &Self) -> bool {
        self.0.id == other.0.id
    }
}
impl Eq for MemoryErasedBitvectorKey {}
impl PartialOrd for MemoryErasedBitvectorKey {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for MemoryErasedBitvectorKey {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0.id.cmp(&other.0.id)
    }
}
impl Hash for MemoryErasedBitvectorKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.id.hash(state);
    }
}
impl MemoryErasedBitvectorKey {
    pub(super) fn requires_checked_match(&self) -> bool {
        self.0.checked_match
    }
}

type Interner = HashMap<u64, Vec<Weak<Record>>>;
fn interner() -> &'static Mutex<Interner> {
    static INTERNER: OnceLock<Mutex<Interner>> = OnceLock::new();
    INTERNER.get_or_init(Mutex::default)
}
impl Drop for Record {
    fn drop(&mut self) {
        let Ok(mut table) = interner().try_lock() else {
            return;
        };
        if let Some(bucket) = table.get_mut(&self.fingerprint) {
            bucket.retain(|entry| entry.strong_count() != 0);
            if bucket.is_empty() {
                table.remove(&self.fingerprint);
            }
        }
    }
}
fn intern(node: Node) -> MemoryErasedBitvectorKey {
    use std::sync::atomic::{AtomicU64, Ordering};
    static NEXT_ID: AtomicU64 = AtomicU64::new(1);
    crate::instrumentation::record_deterministic_work(1);
    let mut hash = std::collections::hash_map::DefaultHasher::new();
    node.hash(&mut hash);
    let fingerprint = hash.finish();
    let mut table = interner().lock().expect("retained_state operand interner");
    let bucket = table.entry(fingerprint).or_default();
    let found = bucket
        .iter()
        .filter_map(Weak::upgrade)
        .find(|record| record.node == node);
    if let Some(record) = found {
        return MemoryErasedBitvectorKey(record);
    }
    bucket.retain(|entry| entry.strong_count() != 0);
    let checked_match = match &node {
        Node::Load(..) | Node::Address(..) => true,
        Node::Binary(_, a, b) => a.requires_checked_match() || b.requires_checked_match(),
        Node::Unary(_, a) => a.requires_checked_match(),
        Node::If(c, a, b) => {
            c.requires_checked_match() || a.requires_checked_match() || b.requires_checked_match()
        }
        Node::Leaf(_) | Node::Exact(_) | Node::ExactOperand(_) => false,
    };
    let record = Arc::new(Record {
        id: NEXT_ID.fetch_add(1, Ordering::Relaxed),
        fingerprint,
        node,
        checked_match,
    });
    bucket.push(Arc::downgrade(&record));
    MemoryErasedBitvectorKey(record)
}

/// The fact identity holds the signed value of a 32-bit equality, even
/// for an unsigned spelling. The index stores just the bits at that width.
pub(super) fn fact_literal(format: MachineIntegerType, value: i128) -> MemoryErasedBitvectorKey {
    let bits = value as u128 & format.format().mask();
    intern(Node::Leaf(crate::kernel::WrittenMachineLeaf::Literal(
        format, bits,
    )))
}

fn leaf_key(leaf: crate::kernel::WrittenMachineLeaf) -> MemoryErasedBitvectorKey {
    if let crate::kernel::WrittenMachineLeaf::Variable(variable) = leaf
        && crate::kernel::is_load_variable(&variable)
        && let Some((_, pointer)) = crate::kernel::registered_load_for_variable(&variable)
        && let Some(kind) = crate::kernel::registered_load_kind_for_variable(&variable)
    {
        return intern(Node::Load(
            Box::new(memory_erased_address_key(&pointer)),
            kind,
        ));
    }
    intern(Node::Leaf(leaf))
}

thread_local! {
    static SHARED_KEYS: std::cell::RefCell<HashMap<u64, MemoryErasedBitvectorKey>> = Default::default();
}

pub(super) fn clear() {
    SHARED_KEYS.with(|memo| memo.borrow_mut().clear());
}

fn get(root: &KernelTerm) -> Option<MemoryErasedBitvectorKey> {
    SHARED_KEYS.with(|memo| memo.borrow().get(&root.id()).cloned())
}

fn exact_guard(guard: crate::kernel::BooleanOperandView<'_>) -> bool {
    guard.is_integer_comparison()
        || guard.is_bool_value_form()
        || guard.pointer_term_operands().is_some()
}

/// A floating read loses its memory only at a load key. Keep calls,
/// conversions, matches and conditionals with opaque guards exact.
pub(super) fn float(input: crate::kernel::FloatOperandView<'_>) -> MemoryErasedBitvectorKey {
    use crate::kernel::{
        BooleanOperandView, FloatOperandView, KernelFloatType, KernelTermNode as K,
        WrittenMachineLeaf,
    };
    let root = input.retained_operand();
    let mut pending = vec![(&root, false)];
    while let Some((term, finish)) = pending.pop() {
        if get(term).is_some() {
            continue;
        }
        crate::instrumentation::record_deterministic_work(1);
        let view = FloatOperandView::from_shared(term).expect("floating operand");
        let children: &[KernelTerm] = match term.node() {
            K::FloatBinary { arguments, .. } => arguments,
            K::FloatNegate { operand } => std::slice::from_ref(operand),
            K::If { arguments } if !exact_guard(BooleanOperandView::Shared(&arguments[0])) => {
                &arguments[1..]
            }
            K::ObservedArgument(_) | K::CallArgument(_) => std::slice::from_ref(
                FloatOperandView::argument_root(term).expect("floating argument"),
            ),
            _ => &[],
        };
        if !finish && !children.is_empty() {
            pending.push((term, true));
            pending.extend(children.iter().rev().map(|child| (child, false)));
            continue;
        }
        let child = |i: usize| get(&children[i]).expect("keyed floating child");
        let key = match term.node() {
            K::Variable(variable) => leaf_key(WrittenMachineLeaf::Variable(*variable)),
            K::FloatLiteral { carrier, bits } => {
                leaf_key(WrittenMachineLeaf::Literal(*carrier, *bits))
            }
            K::FloatRead(read) => {
                let (_, address) = read.parts();
                intern(Node::Load(
                    Box::new(pointer_keys::state_address(address)),
                    view.format().load_kind(),
                ))
            }
            K::FloatNegate { .. } => {
                let op = match view.format() {
                    KernelFloatType::Float32 => BitvectorUnaryOp::Float32Negate,
                    KernelFloatType::Float64 => BitvectorUnaryOp::Float64Negate,
                };
                intern(Node::Unary(op, child(0)))
            }
            K::FloatBinary { operator, .. } => {
                let op = match view.format() {
                    KernelFloatType::Float32 => BitvectorBinaryOp::Float32(*operator),
                    KernelFloatType::Float64 => BitvectorBinaryOp::Float64(*operator),
                };
                intern(Node::Binary(op, child(0), child(1)))
            }
            K::If { arguments } if !children.is_empty() => intern(Node::If(
                Box::new(memory_erased_boolean_operand_key(
                    BooleanOperandView::Shared(&arguments[0]),
                )),
                child(0),
                child(1),
            )),
            K::ObservedArgument(_) | K::CallArgument(_) => child(0),
            K::ImportedScalar(_) => operand(crate::kernel::MachineOperandView::Shared(term)),
            K::FloatConvert { .. } | K::FloatCall(_) | K::If { .. } | K::Match(_) => {
                intern(Node::Exact(term.scalar_storage_key()))
            }
            _ => unreachable!("floating operand"),
        };
        SHARED_KEYS.with(|memo| memo.borrow_mut().insert(term.id(), key));
    }
    get(&root).expect("keyed floating root")
}

fn exact_control(view: crate::kernel::MachineOperandView<'_>) -> MemoryErasedBitvectorKey {
    use crate::kernel::{MachineOperandView as V, SharedMachineIntegerTerm};
    let format = MachineIntegerType::Int32;
    intern(Node::ExactOperand(match view {
        V::Shared(root) => SharedMachineIntegerTerm::observe_shared(
            format,
            root.with_machine_observation_type(format),
        )
        .expect("control observation"),
        V::Old(word) => SharedMachineIntegerTerm::intern(format, word.clone()),
    }))
}

/// Walk only the operators that expose reads to a checked state bridge.
/// Calls and conversions retain the full written identity of their inputs.
pub(super) fn operand(view: crate::kernel::MachineOperandView<'_>) -> MemoryErasedBitvectorKey {
    use crate::kernel::{
        FloatOperandView as F, KernelTermNode as K, MachineOperandView as V,
        WrittenWordSlot as Slot,
    };
    enum Task<'a> {
        Enter(V<'a>),
        Remember(u64),
        Unary(BitvectorUnaryOp),
        Binary(BitvectorBinaryOp),
        If(Box<MemoryErasedConditionKey>),
    }
    let mut pending = vec![Task::Enter(view)];
    let mut values: Vec<MemoryErasedBitvectorKey> = Vec::new();
    while let Some(task) = pending.pop() {
        let view = match task {
            Task::Enter(view) => view,
            Task::Remember(id) => {
                let value = values.last().expect("keyed root").clone();
                SHARED_KEYS.with(|memo| memo.borrow_mut().insert(id, value));
                continue;
            }
            Task::Unary(op) => {
                let input = values.pop().expect("unary input");
                values.push(intern(Node::Unary(op, input)));
                continue;
            }
            Task::Binary(op) => {
                let right = values.pop().expect("right operand");
                let left = values.pop().expect("left operand");
                values.push(intern(Node::Binary(op, left, right)));
                continue;
            }
            Task::If(guard) => {
                let no = values.pop().expect("else arm");
                let yes = values.pop().expect("then arm");
                values.push(intern(Node::If(guard, yes, no)));
                continue;
            }
        };
        if let V::Shared(root) = view {
            if let Some(key) = get(root) {
                values.push(key);
                continue;
            }
            pending.push(Task::Remember(root.id()));
        }
        crate::instrumentation::record_deterministic_work(1);
        if let V::Shared(root) = view {
            let producer = root.retained_observation_producer();
            if root != producer {
                pending.push(Task::Enter(V::Shared(producer)));
                continue;
            }
            let slot = match root.node() {
                K::MachineObservationInput { observation, .. } => observation.written_slot(),
                node => node.written_word_slot(),
            };
            if let Some(slot) = slot {
                values.push(match slot {
                    Slot::Read(read, _) => {
                        let (_, address, kind) = read.written_read_parts();
                        intern(Node::Load(
                            Box::new(memory_erased_address_key(address)),
                            kind,
                        ))
                    }
                    Slot::Address(address, ..) => {
                        intern(Node::Address(Box::new(memory_erased_address_key(address))))
                    }
                    Slot::Compound(word) => operand(V::Shared(word.argument_root())),
                    Slot::Float(root) => float(F::Shared(root)),
                    Slot::Leaf(..) | Slot::Produced(_) => {
                        pending.push(Task::Enter(slot.argument().1));
                        continue;
                    }
                    Slot::Call(_)
                    | Slot::MixedCall(_)
                    | Slot::IntegerConversion(..)
                    | Slot::BoolCast(..) => intern(Node::Exact(
                        crate::kernel::ScalarStorageKey::for_written_slot(slot),
                    )),
                });
                continue;
            }
            match root.node() {
                K::MemoryLoad { address, kind, .. } => {
                    values.push(intern(Node::Load(
                        Box::new(memory_erased_address_key(
                            address.written().expect("retained read address"),
                        )),
                        *kind,
                    )));
                    continue;
                }
                K::IntegerAddress { address, .. } => {
                    values.push(intern(Node::Address(Box::new(memory_erased_address_key(
                        address.written().expect("retained integer address"),
                    )))));
                    continue;
                }
                K::CallArgument(_) | K::ObservedArgument(_) | K::NativeDescriptor(_) => {
                    let selected = if let Some(producer) = root.written_scalar_slot() {
                        retained_scalar(producer).expect("scalar argument").1
                    } else {
                        match root.written_argument().expect("written scalar argument") {
                            PureFunctionArgument::Value(value) => {
                                program_scalar(value).expect("scalar value").1
                            }
                            PureFunctionArgument::SharedMachine(value) => value.operand_view(),
                            _ => unreachable!("scalar argument"),
                        }
                    };
                    pending.push(Task::Enter(selected));
                    continue;
                }
                K::WrittenMachine(_) | K::ImportedScalar(_) | K::MachineObservationInput { .. } => {
                    values.push(intern(Node::Exact(root.scalar_storage_key())));
                    continue;
                }
                _ if F::from_shared(root).is_some() => {
                    values.push(float(F::Shared(root)));
                    continue;
                }
                _ => {}
            }
        } else if let Some((_, address, kind)) = view.written_read_parts() {
            values.push(intern(Node::Load(
                Box::new(memory_erased_address_key(address)),
                kind,
            )));
            continue;
        } else if let Some(address) = view.written_integer_address() {
            values.push(intern(Node::Address(Box::new(memory_erased_address_key(
                address,
            )))));
            continue;
        } else if let Some(operation) = view.float_operation() {
            values.push(float(operation));
            continue;
        }
        if let Some(leaf) = view.written_leaf() {
            values.push(leaf_key(leaf));
        } else if let Some((format, op, [left, right])) = view.binary() {
            pending.extend([
                Task::Binary(BitvectorBinaryOp::Machine(format, op)),
                Task::Enter(right),
                Task::Enter(left),
            ]);
        } else if let Some((encoding, source, destination, child)) = view.cast() {
            pending.extend([
                Task::Unary(encoding.unary(source, destination)),
                Task::Enter(child),
            ]);
        } else if let Some((format, op, child)) = view.unary() {
            pending.extend([
                Task::Unary(BitvectorUnaryOp::Machine(format, op)),
                Task::Enter(child),
            ]);
        } else if let Some((guard, [yes, no])) = view.conditional_view() {
            if exact_guard(guard) {
                values.push(exact_control(view));
            } else {
                pending.extend([
                    Task::If(Box::new(memory_erased_boolean_operand_key(guard))),
                    Task::Enter(no),
                    Task::Enter(yes),
                ]);
            }
        } else if view.fold().is_some() || view.is_match() {
            values.push(exact_control(view));
        } else {
            values.push(intern(Node::Exact(view.written_scalar_key())));
        }
    }
    debug_assert_eq!(values.len(), 1);
    values.pop().expect("keyed operand")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::StoredConditionTerm;
    use crate::kernel::test_terms::{
        binary, int32_literal, int32_var, machine_variable, read_root, read_word, root_condition,
    };
    use crate::kernel::{
        KernelTerm, KernelTermExport, KernelTermNode, KernelType, MachineBinaryOp,
        MachineOperandView as V, ProgramPoint,
    };

    #[test]
    fn float_predicate_keys_preserve_written_width_operands_and_polarity() {
        use crate::kernel::{
            KernelFloatType as F, MachineIntegerType as T, WrittenMachineLeaf as Leaf,
        };
        let _session = crate::kernel::VerificationSession::enter();
        for (format, carrier, op) in [
            (F::Float32, T::UInt32, BitvectorUnaryOp::Float32Negate),
            (F::Float64, T::UInt64, BitvectorUnaryOp::Float64Negate),
        ] {
            let bits = 1u128 << (carrier.format().bits() - 1);
            let zero = format.literal_at(carrier, bits).unwrap();
            let id = Variable(998654);
            let variable = KernelTerm::variable(KernelType::Program(format.program_type()), id);
            let negated = KernelTerm::float_negate(format, variable.clone()).unwrap();
            let negative_zero = intern(Node::Leaf(Leaf::Literal(carrier, bits)));
            let compound = intern(Node::Unary(op, intern(Node::Leaf(Leaf::Variable(id)))));
            let operator = ComparisonOperator::LessThan;
            let classification = FloatClassification::Nan;
            let pair = [zero.clone(), negated.clone()];
            let compare = KernelTerm::float_compare(format, operator, pair.clone()).unwrap();
            let identity = KernelTerm::float_identity(format, pair).unwrap();
            let classify =
                KernelTerm::float_classify(format, classification, negated.clone()).unwrap();
            let exports = KernelTermExport::float_export_count();
            for (root, key) in [
                (
                    identity,
                    MemoryErasedFloatConditionKey::Identity {
                        left: negative_zero.clone(),
                        right: compound.clone(),
                    },
                ),
                (
                    compare,
                    MemoryErasedFloatConditionKey::Comparison {
                        operator,
                        left: negative_zero,
                        right: compound.clone(),
                    },
                ),
                (
                    classify,
                    MemoryErasedFloatConditionKey::Classification {
                        classification,
                        value: compound,
                    },
                ),
            ] {
                let expected = match format {
                    F::Float32 => MemoryErasedConditionKey::Float32(key),
                    F::Float64 => MemoryErasedConditionKey::Float64(key),
                };
                assert_stored_proposition_keys(&root, &expected);
            }
            for root in [variable, zero, negated] {
                assert!(!root.has_cached_machine_leaf());
            }
            assert_eq!(KernelTermExport::float_export_count(), exports);
        }
    }

    #[test]
    fn float_read_keys_ignore_the_state_and_retain_the_address_and_width() {
        use crate::kernel::{FloatOperandView as F, KernelFloatType as T};
        let _session = crate::kernel::VerificationSession::enter();
        let cell = crate::kernel::SymbolicMemory::global_pointer("float-state-key");
        let before = crate::kernel::SymbolicMemory::new().with_block("float-state-key", 16);
        let after = before
            .clone()
            .store(cell.clone(), crate::kernel::int32(1u32));
        let read = |format, memory, pointer: &Address| {
            KernelTerm::float_read(
                format,
                ProgramPoint::starting_at(memory).for_exact_read(),
                pointer.shared().clone(),
            )
        };
        let a = read(T::Float32, &before, &cell);
        let b = read(T::Float32, &after, &cell);
        let wide = read(T::Float64, &after, &cell);
        let moved = read(T::Float32, &after, &cell.offset_by_bytes(4));
        assert_ne!(a, b);
        let exports = KernelTermExport::float_export_count();
        let key = float(F::Shared(&a));
        assert!(key.requires_checked_match());
        assert_eq!(key, float(F::Shared(&b)));
        assert_ne!(key, float(F::Shared(&wide)));
        assert_ne!(key, float(F::Shared(&moved)));
        assert_eq!(
            key,
            intern(Node::Load(
                Box::new(memory_erased_address_key(&cell)),
                LoadKind::Float32
            ))
        );
        for root in [a, b, wide, moved] {
            assert!(!root.has_cached_machine_leaf());
        }
        assert_eq!(KernelTermExport::float_export_count(), exports);
    }

    #[test]
    fn float_conversion_state_keys_are_exact_across_observation_widths() {
        let _session = crate::kernel::VerificationSession::enter();
        // The C float-to-integer conversion `name` of a `float` variable,
        // observed at `format`.
        let conversion = |target: ProgramType, variable: u64, format: MachineIntegerType| {
            let source = KernelTerm::variable(
                KernelType::Program(ProgramType::Float32),
                Variable(variable),
            );
            KernelTerm::numeric_float_convert(target, ProgramType::Float32, source)
                .unwrap()
                .with_machine_observation_type(format)
        };
        for target in [ProgramType::Int32, ProgramType::UInt64] {
            let at = |variable, format| operand(V::Shared(&conversion(target, variable, format)));
            let expected = at(998209, MachineIntegerType::Int32);
            assert_ne!(expected, at(998210, MachineIntegerType::Int32));
            assert!(!expected.requires_checked_match());
            for format in crate::kernel::machine_integer::FORMATS {
                let root = conversion(target, 998209, format);
                let before = KernelTermExport::machine_export_count();
                assert_eq!(operand(V::Shared(&root)), expected, "{format:?}");
                assert_eq!(KernelTermExport::machine_export_count(), before);
            }
        }
    }

    #[test]
    fn state_keys_keep_opaque_call_reads_exact_but_expose_arithmetic_reads() {
        use crate::kernel::SymbolicMemory;
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let address = Address::symbolic(Variable(998_657));
        let before = SymbolicMemory::new();
        let after = before.clone().store(
            address.clone(),
            crate::kernel::test_terms::int32_literal_value(3),
        );
        let make = |memory: &SymbolicMemory| {
            let read = read_word(
                ProgramPoint::starting_at(memory).for_exact_read(),
                Box::new(address.clone()),
                LoadKind::Int32,
            );
            let written =
                crate::kernel::test_terms::written_word_call(format, "state_call", [read.clone()]);
            let typed =
                KernelTerm::machine_word_call(format, "state_call".into(), vec![read.clone()]);
            let sum = binary(format, MachineBinaryOp::Add, read, int32_literal(1));
            let exports = KernelTermExport::machine_export_count();
            let call = operand(V::Shared(&written));
            assert!(!call.requires_checked_match());
            assert_eq!(operand(V::Shared(&typed)), call);
            assert!(!written.node().written_call_has_native_output());
            let arithmetic = operand(V::Shared(&sum));
            assert!(arithmetic.requires_checked_match());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            (call, arithmetic)
        };
        let (a, x) = make(&before);
        let (b, y) = make(&after);
        assert_ne!(a, b);
        assert_eq!(x, y);
    }

    #[test]
    fn conditional_keys_preserve_guard_policy_and_shared_arms() {
        let _session = crate::kernel::VerificationSession::enter();
        for condition in [
            crate::kernel::StoredConditionTerm::variable(Variable(998203)),
            root_condition::int32_equal(int32_var(Variable(998204)), int32_literal(0)),
            crate::kernel::IntegerComparisonOperator::Equal.written(
                crate::kernel::IntegerTerm::Variable(Variable(998205)).into(),
                crate::kernel::IntegerTerm::constant_i64(0).into(),
            ),
        ] {
            // The `int32` arms observed at `format`, as an imported written
            // choice reads its untyped arms.
            let choice = |format: MachineIntegerType| {
                KernelTerm::machine_if_shared(
                    format,
                    [
                        condition.kernel_operand(),
                        int32_var(Variable(998206)).with_machine_observation_type(format),
                        int32_literal(1).with_machine_observation_type(format),
                    ],
                )
            };
            let expected = operand(V::Shared(&choice(MachineIntegerType::Int32)));
            for format in crate::kernel::machine_integer::FORMATS {
                let shared = choice(format);
                let exports = KernelTermExport::machine_export_count();
                assert_eq!(operand(V::Shared(&shared)), expected, "{format:?}");
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }

    #[test]
    fn shared_state_operand_keys_match_written_structure_without_export() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            for op in [
                MachineBinaryOp::Add,
                MachineBinaryOp::Subtract,
                MachineBinaryOp::Multiply,
                MachineBinaryOp::Divide,
                MachineBinaryOp::Remainder,
                MachineBinaryOp::BitwiseAnd,
                MachineBinaryOp::BitwiseOr,
                MachineBinaryOp::BitwiseXor,
                MachineBinaryOp::ShiftLeft,
                MachineBinaryOp::ShiftRight,
            ] {
                let build = |right| {
                    binary(
                        format,
                        op,
                        machine_variable(format, Variable(998201)),
                        machine_variable(format, Variable(right)),
                    )
                };
                let shared = build(998202);
                let exports = KernelTermExport::machine_export_count();
                assert_eq!(
                    operand(V::Shared(&shared)),
                    operand(V::Shared(&build(998202)))
                );
                assert_ne!(
                    operand(V::Shared(&shared)),
                    operand(V::Shared(&build(998203)))
                );
                assert!(!operand(V::Shared(&shared)).requires_checked_match());
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }

    #[test]
    fn retained_read_candidate_keys_keep_kind_and_do_not_build_a_native_load() {
        let _session = crate::kernel::VerificationSession::enter();
        let address = Address::symbolic(Variable(998203));
        let before = crate::kernel::intern_memory(crate::kernel::SymbolicMemory::new());
        let after = crate::kernel::intern_memory(before.memory().clone().store(
            address.clone(),
            crate::kernel::test_terms::int32_literal_value(7),
        ));
        let source = |memory: &SharedMemory, kind| {
            read_word(ProgramPoint::at(memory), Box::new(address.clone()), kind)
        };
        let before_read = source(&before, LoadKind::Int32);
        let after_read = source(&after, LoadKind::Int32);
        let other_kind = source(&after, LoadKind::UInt32);
        let key = |root: &KernelTerm| {
            assert!(matches!(root.node(), KernelTermNode::MemoryLoad { .. }));
            let retained = operand(V::Shared(root));
            assert!(!root.has_cached_machine_leaf());
            retained
        };
        assert_eq!(key(&before_read), key(&after_read));
        assert_ne!(key(&after_read), key(&other_kind));
        let name = crate::kernel::eval::load_variable_for_cell(
            &ProgramPoint::at(&before),
            &address,
            LoadKind::Int32,
        );
        assert_eq!(
            operand(V::Shared(&machine_variable(
                MachineIntegerType::Int32,
                name
            ))),
            key(&before_read)
        );
    }

    #[test]
    fn exact_comparison_keys_preserve_truth_without_exporting_the_condition() {
        let _session = crate::kernel::VerificationSession::enter();
        let variables = |ty: KernelType| {
            [Variable(998241), Variable(998242)].map(|v| KernelTerm::variable(ty.clone(), v))
        };
        let integer = KernelTerm::integer_comparison(
            IntegerComparisonOperator::LessThan,
            variables(KernelType::Integer),
        )
        .unwrap();
        let boolean = KernelTerm::boolean_equal_raw(variables(KernelType::Bool));
        for root in [integer, boolean] {
            for truth in [false, true] {
                let condition =
                    crate::kernel::StoredConditionTerm::from_root(root.clone()).unwrap();
                let goal = Proposition::ConditionIs(condition, truth);
                let MemoryErasedPropositionKey::Exact(Proposition::ConditionIs(stored, polarity)) =
                    memory_erased_proposition_key(&goal)
                else {
                    panic!("comparison requires an exact key");
                };
                assert_eq!(stored.root(), Some(&root));
                assert_eq!(polarity, truth);
            }
        }
    }

    #[test]
    fn state_comparison_keys_encode_negative_bounds_at_the_fact_width() {
        use crate::kernel::MachineIntegerType as T;
        use crate::kernel::machine_integer::comparison::comparison_field_view;
        let _session = crate::kernel::VerificationSession::enter();
        for (source, format, bits) in [
            (T::Int8, T::Int8, 0x80u128),
            (T::Int16, T::Int16, 0xffff),
            (T::Int32, T::Int32, 0x8000_0000),
            (T::UInt32, T::Int32, 0xffff_ffff),
        ] {
            let variable = machine_variable(source, Variable(998260));
            let bound = KernelTerm::machine_word(source, bits);
            let equality = root_condition::written_comparison(
                source,
                CompareRelation::Equal,
                [&variable, &bound],
            );
            let expected = MemoryErasedConditionKey::Comparison(
                BitvectorComparisonOp::Compare(format, CompareRelation::Equal),
                operand(V::Shared(&variable)),
                operand(V::Shared(&KernelTerm::machine_word(format, bits))),
            );
            let exports = KernelTermExport::machine_export_count();
            assert_stored_proposition_keys(equality.root().unwrap(), &expected);
            let imported = KernelTerm::owned_imported_scalar(
                source.program_type(),
                crate::kernel::WrittenWordSlot::rewritten_argument(bound).unwrap(),
            );
            let predicate = KernelTerm::boolean_comparison_raw(
                source,
                CompareRelation::Equal,
                [variable, imported.clone()],
            );
            assert_stored_proposition_keys(&predicate, &expected);
            let Some(crate::kernel::WrittenWordSlot::Leaf(_, output)) =
                imported.node().written_word_slot()
            else {
                panic!("expected an imported literal");
            };
            assert!(output.get().is_none());
            for truth in [true, false] {
                let view = comparison_field_view(equality.producer_view(), truth).unwrap();
                assert_eq!(
                    state_observation_key(view),
                    MemoryErasedPropositionKey::Condition(expected.clone(), truth)
                );
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn observation_keys_select_native_load_candidates_without_proving_them() {
        use crate::kernel::machine_integer::comparison::condition_for_operand_views;
        let _session = crate::kernel::VerificationSession::enter();
        let memory = crate::kernel::intern_memory(
            crate::kernel::SymbolicMemory::new().with_block("retained_state-comparison", 4),
        );
        let pointer = Address::new(
            "retained_state-comparison".into(),
            AddressOffset::constant(0),
        );
        let variable = crate::kernel::load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &pointer,
            LoadKind::Int32,
            4,
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
        );
        let format = MachineIntegerType::Int32;
        let shared = binary(
            format,
            MachineBinaryOp::Add,
            int32_var(variable),
            int32_literal(1),
        );
        let limit = int32_literal(20);
        for relation in [
            CompareRelation::Equal,
            CompareRelation::LessThan,
            CompareRelation::LessEqual,
        ] {
            let native = Proposition::condition_is(
                StoredConditionTerm::machine_compare(
                    format,
                    relation,
                    [V::Shared(&shared), V::Shared(&limit)],
                ),
                true,
            );
            let exports = KernelTermExport::machine_export_count();
            let shared = Proposition::condition_is(
                condition_for_operand_views(
                    format,
                    relation,
                    [V::Shared(&shared), V::Shared(&limit)],
                ),
                true,
            );
            let key = memory_erased_proposition_key(&shared);
            assert_eq!(key, memory_erased_proposition_key(&native));
            assert!(key.requires_checked_match());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn state_operand_memo_tracks_restored_load_registries() {
        let _session = crate::kernel::VerificationSession::enter();
        let empty = crate::kernel::eval::capture_load_variable_registry();
        let memory = crate::kernel::intern_memory(
            crate::kernel::SymbolicMemory::new().with_block("retained_state-key", 4),
        );
        let pointer = Address::new("retained_state-key".into(), AddressOffset::constant(0));
        let variable = crate::kernel::load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &pointer,
            LoadKind::Int32,
            4,
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
        );
        let loaded = crate::kernel::eval::capture_load_variable_registry();
        let shared = KernelTerm::variable(KernelType::Program(ProgramType::Int32), variable);
        let key = operand(V::Shared(&shared));
        assert!(key.requires_checked_match());
        assert_eq!(
            key,
            operand(V::Shared(&read_root(
                MachineIntegerType::Int32,
                crate::kernel::ProgramPoint::at(&memory),
                Box::new(pointer),
                LoadKind::Int32
            )))
        );
        crate::kernel::eval::restore_load_variable_registry(&empty);
        let unregistered = operand(V::Shared(&shared));
        assert_ne!(key, unregistered);
        assert!(!unregistered.requires_checked_match());
        crate::kernel::eval::restore_load_variable_registry(&loaded);
        assert_eq!(key, operand(V::Shared(&shared)));
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/proof/fact_keys/memory_operands/tests.rs");
}
