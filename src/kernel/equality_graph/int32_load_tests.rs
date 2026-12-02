use super::*;
use crate::kernel::MachineCastSpelling;
use crate::kernel::binary_node;
fn var(id: u64) -> OldMachineTerm {
    OldMachineTerm::Variable(Variable(id))
}
fn address(id: u64) -> Address {
    Address::new("array".into(), AddressOffset::scale_int32(var(id), 4))
}
fn load(memory: &SharedMemory, pointer: &Address, bytes: u32) -> OldMachineTerm {
    OldMachineTerm::Variable(crate::kernel::eval::load_variable_for_exact_cell(
        &crate::kernel::ProgramPoint::starting_at((memory).memory()),
        pointer,
        crate::kernel::LoadKind::Int32,
        bytes,
    ))
}
fn memory() -> SharedMemory {
    intern_memory(SymbolicMemory::new().with_block("array", 4096))
}

#[test]
fn arithmetic_pointer_registration_keeps_named_reads_under_unary_and_binary_words() {
    use crate::kernel::{LoadKind, MachineBinaryOp, MachineUnaryOp, ProgramPoint};
    let _session = crate::kernel::VerificationSession::enter();
    let point = ProgramPoint::starting_at(memory().memory());
    let pointer = address(830_151);
    for (format, kind, bytes) in [
        (MachineIntegerType::Int32, LoadKind::Int32, 4),
        (MachineIntegerType::Int64, LoadKind::Bits64, 8),
    ] {
        let named = OldMachineTerm::Variable(crate::kernel::eval::load_variable_for_exact_cell(
            &point, &pointer, kind, bytes,
        ));
        let word = OldMachineTerm::machine_binary(
            format,
            MachineBinaryOp::BitwiseXor,
            var(830_152),
            OldMachineTerm::machine_unary(format, MachineUnaryOp::BitwiseNot, named),
        );
        assert_eq!(
            EqualityGraph::expression_pointer_operands(
                [MachineOperandView::Old(&word)],
                [],
                [],
                [],
                &mut Default::default(),
            ),
            [pointer.clone()]
        );
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/equality_graph/int32_load_tests.rs");
}

#[test]
fn a_16_bit_constant_decides_the_other_read_of_its_cell() {
    use crate::kernel::{CompareRelation, LoadKind as K, MachineIntegerType as M};
    let _session = crate::kernel::VerificationSession::enter();
    let point = crate::kernel::ProgramPoint::starting_at(memory().memory());
    let read = |kind| {
        OldMachineTerm::Variable(crate::kernel::eval::load_variable_for_exact_cell(
            &point,
            &address(1),
            kind,
            2,
        ))
    };
    let (signed, unsigned) = (read(K::Int16), read(K::UInt16));
    let equal = |format, left: &OldMachineTerm, value: i64| {
        crate::kernel::StoredConditionTerm::from_written_machine_comparison(
            format,
            CompareRelation::Equal,
            [
                &left,
                &OldMachineTerm::narrow_constant(format, value as u16 as u128),
            ],
        )
    };
    for (signed_value, unsigned_value) in [
        (0, 0),
        (7, 7),
        (32_767, 32_767),
        (-32_768, 32_768),
        (-1, 65_535),
        (-200, 65_336),
    ] {
        let from_signed = PureFactContext::new()
            .assume_condition_field(equal(M::Int16, &signed, signed_value), true);
        assert_eq!(
            from_signed.decide_boolean_operand(
                equal(M::UInt16, &unsigned, unsigned_value).producer_view()
            ),
            Some(true),
            "int16 read == {signed_value}"
        );
        assert_eq!(
            from_signed.decide_boolean_operand(
                equal(M::UInt16, &unsigned, (unsigned_value + 1) % 65_536).producer_view()
            ),
            Some(false)
        );
        let from_unsigned = PureFactContext::new()
            .assume_condition_field(equal(M::UInt16, &unsigned, unsigned_value), true);
        assert_eq!(
            from_unsigned
                .decide_boolean_operand(equal(M::Int16, &signed, signed_value).producer_view()),
            Some(true),
            "uint16 read == {unsigned_value}"
        );
    }
}

/// Rule K8 as a relation: a sum of the `int32` widenings of `n` narrow
/// loads is interned with constant work per widening, and is σ of the
/// `uint32` sum of the loads' `uint32` widenings (R-dist and R-comp), at
/// every size.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.0s in the parallel gate"]
fn widening_chains_are_related_with_constant_work_per_widening() {
    let _session = crate::kernel::VerificationSession::enter();
    let point = crate::kernel::ProgramPoint::starting_at(memory().memory());
    let read = |index: u64| {
        OldMachineTerm::Variable(crate::kernel::eval::load_variable_for_exact_cell(
            &point,
            &address(10_000 + index),
            crate::kernel::LoadKind::UInt8,
            1,
        ))
    };
    let widen = |value: OldMachineTerm| OldMachineTerm::Cast {
        spelling: MachineCastSpelling::Generic,
        value: Box::new(value),
        from: MachineIntegerType::UInt8,
        to: MachineIntegerType::Int32,
    };
    let sizes = [8_u64, 32, 128, 512];
    let cold_reads = crate::kernel::eval::capture_load_variable_registry();
    let mut samples = Vec::new();
    for size in sizes {
        crate::kernel::eval::restore_load_variable_registry(&cold_reads);
        // Keep descriptor caches and term-bridge imports cold at every sample size.
        crate::kernel::clear_machine_observation_memo();
        let word = |value: OldMachineTerm| OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            value: Box::new(value),
            from: MachineIntegerType::UInt8,
            to: MachineIntegerType::UInt32,
        };
        let mut widened = widen(read(0));
        let mut words = word(read(0));
        for index in 1..size {
            widened = binary_node!(Int32, Add, Box::new(widened), Box::new(widen(read(index))));
            words = binary_node!(UInt32, Add, Box::new(words), Box::new(word(read(index))));
        }
        let words = OldMachineTerm::sign_cast32(
            MachineIntegerType::UInt32,
            MachineIntegerType::Int32,
            words,
        );
        let mut graph = EqualityGraph::default();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            graph.add_int32_equality(&widened, &var(900_000 + size));
        });
        assert!(
            graph.are_int32_equal(&var(900_000 + size), &words),
            "size {size}"
        );
        samples.push(work);
    }
    let per_widening =
        |i: usize| (samples[i + 1] - samples[i]) as f64 / (sizes[i + 1] - sizes[i]) as f64;
    for i in 1..sizes.len() - 1 {
        assert_eq!(per_widening(i), per_widening(0), "{samples:?}");
    }
}

#[test]
fn structural_read_graph_registration_keeps_native_version_identity() {
    use crate::kernel::{KernelTermImport, MachineIntegerType, MachineOperandView as V};
    let _session = crate::kernel::VerificationSession::enter();
    let before = memory();
    let pointer = address(993180);
    crate::kernel::eval::record_load_access_width(before.memory(), &pointer, 4);
    let named =
        crate::kernel::canonical_form_of_load(before.clone(), pointer.clone(), LoadKind::Int32);
    let beside = intern_memory(before.memory().clone().store(
        Address::new("beside-array".into(), AddressOffset::constant(0)),
        ProgramValue::Int32(var(993182)),
    ));
    let raw = OldMachineTerm::read_named(
        ProgramPoint::at(&beside),
        Box::new(pointer.clone()),
        LoadKind::Int32,
    );
    let root = KernelTermImport::default()
        .machine_arithmetic(MachineIntegerType::Int32, &raw)
        .unwrap();
    let source = KernelTermImport::default()
        .machine_arithmetic(MachineIntegerType::Int32, &named)
        .unwrap();
    let native = EqualityGraph::default().are_int32_equal(&named, &raw);
    assert!(native);
    assert_eq!(
        EqualityGraph::default().are_int32_equal(V::Shared(&source), V::Shared(&root)),
        native
    );
    assert_eq!(root.machine_read_leaf(), Some(&raw));
    let changed = OldMachineTerm::read_named(
        ProgramPoint::at(
            &(intern_memory(
                before
                    .memory()
                    .clone()
                    .store(pointer.clone(), ProgramValue::Int32(var(993183))),
            )),
        ),
        Box::new(pointer),
        LoadKind::Int32,
    );
    let changed = KernelTermImport::default()
        .machine_arithmetic(MachineIntegerType::Int32, &changed)
        .unwrap();
    assert!(!EqualityGraph::default().are_int32_equal(V::Shared(&source), V::Shared(&changed)));
}

#[test]
fn structural_word_read_requires_its_explicit_store_equation() {
    use crate::kernel::{KernelTermImport, MachineIntegerType, MachineOperandView as V};
    let _session = crate::kernel::VerificationSession::enter();
    let value = OldMachineTerm::PureFunctionApplication {
        name: "opaque_read_value".into(),
        arguments: vec![var(993184)],
    };
    let pointer = address(993185);
    let retained_state = intern_memory(
        memory()
            .memory()
            .clone()
            .store(pointer.clone(), ProgramValue::Int32(value.clone())),
    );
    // The typed word producer supplies its access width before graph queries.
    crate::kernel::eval::record_load_access_width(retained_state.memory(), &pointer, 4);
    let read = OldMachineTerm::read_named(
        ProgramPoint::at(&retained_state),
        Box::new(pointer),
        LoadKind::Int32,
    );
    let shared = KernelTermImport::default()
        .machine_arithmetic(MachineIntegerType::Int32, &read)
        .unwrap();
    let empty = PureFactContext::new();
    assert!(
        !empty
            .equality_graph
            .are_int32_equal(V::Shared(&shared), V::Old(&value)),
        "registering a read must not import its cached value"
    );
    assert!(!empty.equality_graph.are_int32_equal(&read, &value));
    let equation = crate::kernel::memory_history::store_value_equation(
        retained_state.memory(),
        &address(993185),
        &ProgramValue::Int32(value.clone()),
    )
    .expect("word store equation");
    let established = empty.clone().assume_proposition(equation);
    assert!(
        established
            .equality_graph
            .are_int32_equal(V::Shared(&shared), V::Old(&value))
    );
    assert!(
        !empty
            .equality_graph
            .are_int32_equal(V::Shared(&shared), V::Old(&value))
    );
    assert_eq!(shared.machine_read_leaf(), Some(&read));
}

/// The access width recorded at an address belongs to the function being
/// verified: a later function whose symbolic address recurs, or whose state
/// interns to an earlier function's, reads its own cell, of its own type, and
/// must not inherit the earlier load's width.
#[test]
fn a_load_width_does_not_outlive_its_function() {
    let _session = crate::kernel::VerificationSession::enter();
    let state = memory();
    let pointer = address(993190);
    crate::kernel::eval::begin_load_origin_epoch();
    crate::kernel::eval::record_load_access_width(state.memory(), &pointer, 8);
    assert_eq!(
        crate::kernel::eval::recorded_load_access_width(&state, &pointer),
        Some(8)
    );
    crate::kernel::eval::begin_load_origin_epoch();
    assert_eq!(
        crate::kernel::eval::recorded_load_access_width(&state, &pointer),
        None
    );
    crate::kernel::eval::record_load_access_width(state.memory(), &pointer, 4);
    assert_eq!(
        crate::kernel::eval::recorded_load_access_width(&state, &pointer),
        Some(4)
    );
}
