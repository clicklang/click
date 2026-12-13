use super::*;
use crate::kernel::{
    KernelTerm, KernelTermExport, KernelType, MachineBinaryOp, MachineOperandView as V,
    SharedMachineIntegerTerm, VerificationSession,
};

use crate::kernel::test_terms::{
    binary, int32_fold_node, int32_literal, int32_var, machine_if, machine_literal,
    machine_variable, read_word, shared_machine,
};

/// The `int32` fold over `0..2` from `initial` with `body`, unsimplified.
fn fold_node(initial: KernelTerm, accumulator: u64, item: u64, body: KernelTerm) -> KernelTerm {
    int32_fold_node(
        int32_literal(0),
        int32_literal(2),
        initial,
        Variable(accumulator),
        Variable(item),
        body,
    )
}
fn offset(
    value: SharedMachineIntegerTerm,
    width: i64,
    unsigned: bool,
) -> crate::kernel::AddressOffset {
    if matches!(
        value.ty(),
        MachineIntegerType::Int32 | MachineIntegerType::UInt32
    ) {
        AddressOffset::int32_scaled(value, width)
    } else {
        AddressOffset::int64_scaled(value, width, unsigned)
    }
}
fn fact(offset: crate::kernel::AddressOffset) -> Proposition {
    Proposition::condition_is(
        StoredConditionTerm::written_offset_equal(&offset, &AddressOffset::constant(0)),
        true,
    )
}
fn quantified(variable: Variable, offset: crate::kernel::AddressOffset) -> Proposition {
    crate::kernel::quantifiers::test_forall(
        crate::kernel::BinderName::written("index"),
        variable,
        Sort::ProgramInteger(MachineIntegerType::Int32),
        fact(offset),
    )
}
fn bindings() -> AlphaBindings {
    AlphaBindings {
        integer: BTreeMap::new(),
        bitvector: BTreeMap::new(),
        algebraic: BTreeMap::new(),
        integer_scope: 0,
        bitvector_scope: 0,
        next_scope_id: 1,
        state_aware: false,
        checked_state_binder: None,
        raw_state_load_seen: false,
        registered_load_stack: BTreeSet::new(),
        registered_load_memo: HashMap::new(),
        pointer_load_stack: BTreeSet::new(),
        pointer_load_memo: HashMap::new(),
        load_interner: None,
        work_units: 0,
    }
}

#[test]
fn pointer_index_keys_match_native_arithmetic_and_opaque_binders() {
    let _session = VerificationSession::enter();
    for ty in [
        MachineIntegerType::Int32,
        MachineIntegerType::UInt32,
        MachineIntegerType::Int64,
        MachineIntegerType::UInt64,
    ] {
        let x = machine_variable(ty, Variable(1019001));
        let fold = fold_node(
            int32_var(Variable(1019001)),
            1019002,
            1019003,
            int32_var(Variable(1019002)),
        );
        let choice = machine_if(
            &crate::kernel::StoredConditionTerm::variable(Variable(1019004)),
            x.clone(),
            machine_literal(ty, 3),
        );
        for leaf in [x.clone(), fold, choice] {
            for op in [
                MachineBinaryOp::Add,
                MachineBinaryOp::Subtract,
                MachineBinaryOp::Multiply,
                MachineBinaryOp::BitwiseAnd,
            ] {
                let leaf_root = leaf.with_machine_observation_type(ty);
                let root =
                    KernelTerm::machine_binary_shared(ty, op, [leaf_root.clone(), leaf_root]);
                let value = SharedMachineIntegerTerm::from_shared(ty, root.clone()).unwrap();
                let exports = KernelTermExport::machine_export_count();
                let actual_alpha =
                    alpha_machine_key::<true>(value.operand_view(), &mut bindings(), &mut 0);
                assert!(actual_alpha.is_some(), "{root:?}");
                let expected_state = memory_operands::operand(V::Shared(&root));
                let key = memory_erased_address_offset_key(
                    &(offset(value.clone(), 4, ty == MachineIntegerType::UInt64)).clone(),
                );
                let (MemoryErasedAddressOffsetNode::Int32Scaled { value: actual, .. }
                | MemoryErasedAddressOffsetNode::Int64Scaled { value: actual, .. }) = key.node()
                else {
                    panic!("scaled key")
                };
                assert_eq!(actual, &expected_state);
                assert!(
                    proposition_identity_key(&fact(offset(
                        value,
                        4,
                        ty == MachineIntegerType::UInt64
                    )))
                    .is_some()
                );
                assert_eq!(exports, KernelTermExport::machine_export_count());
            }
        }
    }
}

#[test]
fn pointer_index_keys_preserve_quantifiers_free_variables_and_stride() {
    let _session = VerificationSession::enter();
    let build = |bound, free, width, unsigned, ty| {
        let term = binary(
            ty,
            MachineBinaryOp::Add,
            machine_variable(ty, Variable(bound)),
            machine_variable(ty, Variable(free)),
        );
        quantified(
            Variable(bound),
            offset(shared_machine(ty, term), width, unsigned),
        )
    };
    for ty in [
        MachineIntegerType::Int32,
        MachineIntegerType::Int64,
        MachineIntegerType::UInt64,
    ] {
        let a = build(1019010, 1019012, 4, false, ty);
        let b = build(1019011, 1019012, 4, false, ty);
        let exports = KernelTermExport::machine_export_count();
        assert!(propositions_are_alpha_equal(&a, &b));
        let facts = crate::kernel::proof::PureFactStore::from_ordered(std::slice::from_ref(&a));
        assert_eq!(facts.matching_quantified_fact(&b), Some(a.clone()));
        for different in [
            build(1019011, 1019013, 4, false, ty),
            build(1019011, 1019012, 8, false, ty),
        ] {
            assert!(!propositions_are_alpha_equal(&a, &different));
            assert!(facts.matching_quantified_fact(&different).is_none());
        }
        if ty != MachineIntegerType::Int32 {
            assert!(!propositions_are_alpha_equal(
                &a,
                &build(1019011, 1019012, 4, true, ty)
            ));
        }
        assert_eq!(exports, KernelTermExport::machine_export_count());
    }
}

#[test]
fn pointer_index_keys_erase_states_only_for_candidate_selection() {
    let _session = VerificationSession::enter();
    let pointer = crate::kernel::SymbolicMemory::global_pointer("key-read");
    let before = crate::kernel::SymbolicMemory::new().with_block("key-read", 16);
    let after = before.clone().store(
        pointer.clone(),
        crate::kernel::test_terms::int32_literal_value(7),
    );
    let make = |memory, kind| {
        let load = read_word(
            crate::kernel::ProgramPoint::at(&(crate::kernel::intern_memory(memory))),
            Box::new(pointer.clone()),
            kind,
        );
        let sum = binary(
            MachineIntegerType::Int32,
            MachineBinaryOp::Add,
            load.clone(),
            load,
        );
        fact(offset(
            shared_machine(MachineIntegerType::Int32, sum),
            4,
            false,
        ))
    };
    let a = make(before.clone(), LoadKind::Int32);
    let b = make(after, LoadKind::Int32);
    let different_kind = make(before, LoadKind::UInt8);
    let exports = KernelTermExport::machine_export_count();
    let key = memory_erased_proposition_key(&a);
    assert_eq!(key, memory_erased_proposition_key(&b));
    assert!(key.requires_checked_match());
    assert_ne!(key, memory_erased_proposition_key(&different_kind));
    assert_ne!(
        proposition_identity_key(&a).unwrap(),
        proposition_identity_key(&b).unwrap()
    );
    assert!(alpha_proposition_key::<false>(&a, &mut BTreeMap::new(), &mut 0).is_none());
    assert_eq!(exports, KernelTermExport::machine_export_count());
}

#[test]
fn pointer_index_fold_keys_restore_shadowed_binders_and_keep_free_variables() {
    let _session = VerificationSession::enter();
    let make = |bound, item, free| {
        let ty = MachineIntegerType::Int32;
        let leaf = fold_node(
            int32_var(Variable(bound)),
            bound,
            item,
            binary(
                ty,
                MachineBinaryOp::Add,
                int32_var(Variable(bound)),
                int32_var(Variable(free)),
            ),
        );
        let repeated =
            KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Add, [leaf.clone(), leaf]);
        let root = KernelTerm::machine_binary_shared(
            ty,
            MachineBinaryOp::Add,
            [
                repeated,
                KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(bound)),
            ],
        );
        quantified(
            Variable(bound),
            offset(
                SharedMachineIntegerTerm::from_shared(ty, root).unwrap(),
                4,
                false,
            ),
        )
    };
    let a = make(1019030, 1019031, 1019032);
    let b = make(1019033, 1019034, 1019032);
    let different = make(1019033, 1019034, 1019035);
    let exports = KernelTermExport::machine_export_count();
    assert!(propositions_are_alpha_equal(&a, &b));
    assert!(!propositions_are_alpha_equal(&a, &different));
    assert_eq!(exports, KernelTermExport::machine_export_count());
}

mod scaling_tests {
    use super::*;
    include!("../../../scaling_tests/kernel/proof/fact_keys/pointer_index_tests.rs");
}
