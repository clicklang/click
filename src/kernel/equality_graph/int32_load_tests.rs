use super::*;
use crate::kernel::test_terms::{
    binary_root, int32_value, int32_var, machine_variable, read_root, root_condition,
    scale_int32_root,
};
fn var(id: u64) -> KernelTerm {
    int32_var(Variable(id))
}
fn address(id: u64) -> Address {
    Address::new("array".into(), scale_int32_root(var(id), 4))
}
fn load(point: &crate::kernel::ProgramPoint, pointer: &Address, bytes: u32) -> KernelTerm {
    int32_var(crate::kernel::eval::load_variable_for_exact_cell(
        point,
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
        let named = machine_variable(
            format,
            crate::kernel::eval::load_variable_for_exact_cell(&point, &pointer, kind, bytes),
        );
        let complement = KernelTerm::machine_unary_folded(
            format,
            MachineUnaryOp::BitwiseNot,
            MachineOperandView::Shared(&named),
        );
        let word = KernelTerm::machine_binary_folded(
            format,
            MachineBinaryOp::BitwiseXor,
            [
                MachineOperandView::Shared(&machine_variable(format, Variable(830_152))),
                MachineOperandView::Shared(&complement),
            ],
        );
        assert_eq!(
            EqualityGraph::expression_pointer_operands(
                [MachineOperandView::Shared(&word)],
                [],
                [],
                [],
                &mut Default::default(),
            ),
            std::slice::from_ref(&pointer)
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
    let read = |format, kind| {
        machine_variable(
            format,
            crate::kernel::eval::load_variable_for_exact_cell(&point, &address(1), kind, 2),
        )
    };
    let (signed, unsigned) = (read(M::Int16, K::Int16), read(M::UInt16, K::UInt16));
    let equal = |format, left: &KernelTerm, value: i64| {
        root_condition::written_comparison(
            format,
            CompareRelation::Equal,
            [
                left,
                &crate::kernel::test_terms::machine_literal(format, value as u16 as u128),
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
        machine_variable(
            MachineIntegerType::UInt8,
            crate::kernel::eval::load_variable_for_exact_cell(
                &point,
                &address(10_000 + index),
                crate::kernel::LoadKind::UInt8,
                1,
            ),
        )
    };
    let widen = |value: KernelTerm| {
        crate::kernel::test_terms::machine_cast(
            MachineIntegerType::UInt8,
            MachineIntegerType::Int32,
            value,
        )
    };
    let sizes = [8_u64, 32, 128, 512];
    let cold_reads = crate::kernel::eval::capture_load_variable_registry();
    let mut samples = Vec::new();
    for size in sizes {
        crate::kernel::eval::restore_load_variable_registry(&cold_reads);
        // Keep descriptor caches and term-bridge imports cold at every sample size.
        crate::kernel::clear_machine_observation_memo();
        let word = |value: KernelTerm| {
            crate::kernel::test_terms::machine_cast(
                MachineIntegerType::UInt8,
                MachineIntegerType::UInt32,
                value,
            )
        };
        let mut widened = widen(read(0));
        let mut words = word(read(0));
        for index in 1..size {
            widened = binary_root!(Int32, Add, widened, widen(read(index)));
            words = binary_root!(UInt32, Add, words, word(read(index)));
        }
        let words = words
            .with_machine_observation_type(MachineIntegerType::UInt32)
            .checking_machine_cast(MachineIntegerType::UInt32, MachineIntegerType::Int32);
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
fn structural_word_read_requires_its_explicit_store_equation() {
    use crate::kernel::{MachineIntegerType, MachineOperandView as V};
    let _session = crate::kernel::VerificationSession::enter();
    let value = crate::kernel::test_terms::word_call(
        MachineIntegerType::Int32,
        "opaque_read_value",
        vec![var(993184)],
    );
    let pointer = address(993185);
    let retained_state = intern_memory(
        memory()
            .memory()
            .clone()
            .store(pointer.clone(), int32_value(value.clone())),
    );
    // The typed word producer supplies its access width before graph queries.
    let shared = read_root(
        MachineIntegerType::Int32,
        ProgramPoint::at(&retained_state),
        Box::new(pointer),
        LoadKind::Int32,
    );
    let empty = PureFactContext::new();
    assert!(
        !empty
            .equality_graph
            .are_int32_equal(V::Shared(&shared), V::Shared(&value)),
        "registering a read must not import its cached value"
    );
    let equation = crate::kernel::memory_history::store_value_equation(
        retained_state.memory(),
        &address(993185),
        &int32_value(value.clone()),
    )
    .expect("word store equation");
    let established = empty.clone().assume_proposition(equation);
    assert!(
        established
            .equality_graph
            .are_int32_equal(V::Shared(&shared), V::Shared(&value))
    );
    assert!(
        !empty
            .equality_graph
            .are_int32_equal(V::Shared(&shared), V::Shared(&value))
    );
}

/// A read's recorded access width belongs to the function being verified: a
/// later function whose state interns to an earlier function's, and whose
/// read has the same key, reads its own cell, of its own type, and must not
/// inherit the earlier read's width.
#[test]
fn a_read_width_does_not_outlive_its_function() {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = address(993190);
    let site = crate::kernel::ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
    let width = || crate::kernel::eval::read_access_width(&site, &pointer, LoadKind::Int32);
    crate::kernel::eval::begin_load_origin_epoch();
    crate::kernel::eval::record_read_access_width(&site, &pointer, LoadKind::Int32, 8);
    assert_eq!(width(), Some(8));
    crate::kernel::eval::begin_load_origin_epoch();
    assert_eq!(width(), None);
    crate::kernel::eval::record_read_access_width(&site, &pointer, LoadKind::Int32, 4);
    assert_eq!(width(), Some(4));
}
