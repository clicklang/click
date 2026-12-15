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
    Exact(OldMachineTerm),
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

pub(super) fn written(term: &OldMachineTerm) -> MemoryErasedBitvectorKey {
    if let Some(leaf) = crate::kernel::MachineOperandView::from(term).written_leaf() {
        return leaf_key(leaf);
    }
    // Conversions remain exact opaque keys, with the same identity on both
    // sides of the native/shared boundary. Import without evaluating the call.
    if let Some(root) =
        crate::kernel::KernelTermImport::default().float_to_machine(MachineIntegerType::Int32, term)
    {
        return operand(crate::kernel::MachineOperandView::Shared(&root));
    }
    if matches!(term, OldMachineTerm::PureFunctionApplication { .. })
        && let Some(root) = crate::kernel::KernelTermImport::default()
            .machine_arithmetic(MachineIntegerType::Int32, term)
    {
        return operand(crate::kernel::MachineOperandView::Shared(&root));
    }
    let node = match term {
        OldMachineTerm::IntegerAddress(pointer, _) => {
            Node::Address(Box::new(memory_erased_address_key(pointer)))
        }
        OldMachineTerm::MemoryLoad(_, pointer, kind) => {
            Node::Load(Box::new(memory_erased_address_key(pointer)), *kind)
        }
        // Keep the existing opaque If boundary for Integer and Bool
        // predicates; only top-level machine observations have a key view.
        OldMachineTerm::If {
            condition,
            then_term,
            else_term,
        } if !condition.producer_view().is_integer_comparison()
            && !condition.producer_view().is_bool_value_form()
            && condition.producer_view().pointer_term_operands().is_none() =>
        {
            Node::If(
                Box::new(memory_erased_boolean_operand_key(condition.producer_view())),
                memory_erased_bitvector_key(then_term),
                memory_erased_bitvector_key(else_term),
            )
        }
        OldMachineTerm::If { .. }
        | OldMachineTerm::RangeFold { .. }
        | OldMachineTerm::AlgebraicMatch { .. } => {
            Node::ExactOperand(crate::kernel::SharedMachineIntegerTerm::intern(
                MachineIntegerType::Int32,
                term.clone(),
            ))
        }
        term => {
            if let Some((operator, left, right)) = term.as_binary() {
                Node::Binary(
                    operator,
                    memory_erased_bitvector_key(left),
                    memory_erased_bitvector_key(right),
                )
            } else if let Some((operator, value)) = term.as_unary() {
                Node::Unary(operator, memory_erased_bitvector_key(value))
            } else {
                Node::Exact(term.clone())
            }
        }
    };
    intern(node)
}

thread_local! {
    static SHARED_KEYS: std::cell::RefCell<HashMap<u64, MemoryErasedBitvectorKey>> = Default::default();
}

pub(super) fn clear() {
    SHARED_KEYS.with(|memo| memo.borrow_mut().clear());
}

pub(super) fn operand(view: crate::kernel::MachineOperandView<'_>) -> MemoryErasedBitvectorKey {
    use crate::kernel::{KernelTermNode, MachineOperandView as V};
    let V::Shared(root) = view else {
        let V::Old(term) = view else { unreachable!() };
        return written(term);
    };
    let get = |root: &crate::kernel::KernelTerm| {
        SHARED_KEYS.with(|memo| memo.borrow().get(&root.id()).cloned())
    };
    let mut pending = vec![(root.clone(), false)];
    while let Some((root, finish)) = pending.pop() {
        if get(&root).is_some() {
            continue;
        }
        crate::instrumentation::record_deterministic_work(1);
        let view = V::Shared(&root);
        let held_read = if matches!(root.node(), KernelTermNode::WrittenMachine(_)) {
            root.held_written_machine_read()
        } else {
            None
        };
        // Retained inputs are keyed by written() below. Their children belong
        // to the native expression and have no shared IDs to schedule here.
        let children = if held_read.is_some() || root.retained_machine_input().is_some() {
            Vec::new()
        } else if let Some((_, _, children)) = view.binary() {
            children.into_iter().collect::<Vec<_>>()
        } else if let Some((_, _, _, child)) = view.cast() {
            vec![child]
        } else if let Some((_, _, child)) = view.unary() {
            vec![child]
        } else if let Some((_, children)) = view.conditional_view() {
            children.into_iter().collect()
        } else {
            Vec::new()
        };
        if !finish && !children.is_empty() {
            pending.push((root.clone(), true));
            for child in children.into_iter().rev() {
                let V::Shared(child) = child else {
                    unreachable!()
                };
                if get(child).is_none() {
                    pending.push((child.clone(), false));
                }
            }
            continue;
        }
        let child_key = |child| {
            let V::Shared(child) = child else {
                unreachable!()
            };
            get(child).expect("keyed child")
        };
        let key = if let Some(read) = held_read {
            let (_, address, kind) = read.written_read_parts();
            intern(Node::Load(
                Box::new(memory_erased_address_key(address)),
                kind,
            ))
        } else if let KernelTermNode::IntegerAddress { address, .. } = root.node()
            && let Some(written) = address.borrow_written_address()
        {
            intern(Node::Address(Box::new(memory_erased_address_key(written))))
        } else if let KernelTermNode::MemoryLoad { address, kind, .. } = root.node() {
            // This is a candidate key. It forgets the read state and keeps
            // the exact address policy and load kind used by native keys.
            intern(Node::Load(
                Box::new(memory_erased_address_key(
                    address.written().expect("retained read address"),
                )),
                *kind,
            ))
        } else if matches!(
            root.node(),
            crate::kernel::KernelTermNode::MachineWordCall { .. }
                | crate::kernel::KernelTermNode::Fold(_)
                | crate::kernel::KernelTermNode::Match(_)
                | crate::kernel::KernelTermNode::FloatConvert { .. }
        ) {
            intern(Node::ExactOperand(
                crate::kernel::SharedMachineIntegerTerm::observe_shared(
                    MachineIntegerType::Int32,
                    root.with_machine_observation_type(MachineIntegerType::Int32),
                )
                .expect("machine fold"),
            ))
        } else if let Some(value) = root
            .machine_conversion_leaf()
            .or_else(|| root.written_machine_input())
        {
            written(value)
        } else if let Some(leaf) = view.written_leaf() {
            leaf_key(leaf)
        } else if let Some((format, op, [a, b])) = view.binary() {
            intern(Node::Binary(
                BitvectorBinaryOp::Machine(format, op),
                child_key(a),
                child_key(b),
            ))
        } else if let Some((encoding, source, destination, child)) = view.cast() {
            intern(Node::Unary(
                encoding.unary(source, destination),
                child_key(child),
            ))
        } else if let Some((format, op, child)) = view.unary() {
            intern(Node::Unary(
                BitvectorUnaryOp::Machine(format, op),
                child_key(child),
            ))
        } else if let Some((condition, [left, right])) = view.conditional_view() {
            if condition.is_integer_comparison()
                || condition.is_bool_value_form()
                || condition.pointer_term_operands().is_some()
            {
                intern(Node::ExactOperand(
                    crate::kernel::SharedMachineIntegerTerm::observe_shared(
                        MachineIntegerType::Int32,
                        root.with_machine_observation_type(MachineIntegerType::Int32),
                    )
                    .expect("conditional observation"),
                ))
            } else {
                intern(Node::If(
                    Box::new(memory_erased_boolean_operand_key(condition)),
                    child_key(left),
                    child_key(right),
                ))
            }
        } else {
            unreachable!("shared machine operand fragment")
        };
        SHARED_KEYS.with(|memo| memo.borrow_mut().insert(root.id(), key));
    }
    get(root).expect("keyed root")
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
