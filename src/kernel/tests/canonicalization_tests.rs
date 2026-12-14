// These tests exercise discovery explicitly through kernel::search::ProofSearch.
use super::*;
use crate::kernel::eval::canonical_root;
use crate::kernel::test_terms::*;
use crate::kernel::{CompareRelation, MachineIntegerType, OverflowOperation};
use crate::kernel::{MachineCastSpelling, OldMachineTerm, cast_term};

// --- the canonicalization model's production invariants -------------------
// See docs/internals/canonicalization.md.
// Address indices retain shared structural reads. Loaded pointer values still
// use registered observations and defining facts. These tests drive both real
// production boundaries; direct construction alone does not establish them.

/// Walks every pointer offset reachable from a value, collecting the
/// load variables found in scaled positions and rejecting any
/// reachable raw `MemoryLoad` inside an `Int32Scaled` value.
fn collect_offset_load_variables_from_value(
    value: &ProgramValue,
    load_variables: &mut BTreeSet<Variable>,
) {
    match value.numeric_value() {
        ProgramValue::PointerInteger(_) => unreachable!("numeric projection"),
        ProgramValue::Void | ProgramValue::Parameter(_) => {}
        ProgramValue::Pointer(pointer) => {
            collect_offset_load_variables_from_offset(&pointer.offset.clone(), load_variables);
        }
        word => {
            let term = crate::kernel::spec::program_value_bitvector_term(word)
                .expect("arithmetic test value");
            collect_offset_load_variables_from_term(&term, load_variables);
        }
    }
}

#[test]
fn floating_values_keep_their_declared_width_and_opaque_payload() {
    let float_pointer = Address::new("float-storage".into(), AddressOffset::constant(0));
    let float_value = crate::kernel::float32(crate::kernel::FloatWord::int32_bits(0x8000_0000));
    let float_memory = SymbolicMemory::new()
        .with_block("float-storage", 4)
        .store(float_pointer.clone(), float_value.clone());
    assert_eq!(float_value.program_type(), ProgramType::Float32);
    assert_eq!(float_value.byte_width(), 4);
    assert!(ProgramType::Float32.accepts(&float_value));
    assert_eq!(
        float_memory.load(&float_pointer),
        ExpressionOutcome::Value(float_value.clone())
    );
    assert_eq!(
        ProgramPoint::of_memory(&float_memory)
            .symbolic_float32_load(&float_pointer)
            .program_type(),
        ProgramType::Float32
    );

    let double_pointer = Address::new("double-storage".into(), AddressOffset::constant(0));
    let double_value =
        crate::kernel::float64(crate::kernel::FloatWord::uint64_bits(0x7ff8_0000_0000_0001));
    let double_memory = SymbolicMemory::new()
        .with_block("double-storage", 8)
        .store(double_pointer.clone(), double_value.clone());
    assert_eq!(double_value.program_type(), ProgramType::Float64);
    assert_eq!(double_value.byte_width(), 8);
    assert!(ProgramType::Float64.accepts(&double_value));
    assert_eq!(
        double_memory.load(&double_pointer),
        ExpressionOutcome::Value(double_value)
    );
    assert_eq!(
        ProgramPoint::of_memory(&double_memory)
            .symbolic_float64_load(&double_pointer)
            .program_type(),
        ProgramType::Float64
    );
}

/// Walks a term in value position: load atoms are legitimate here, but
/// their pointers' offsets must satisfy the no-raw-load invariant.
fn collect_offset_load_variables_from_term(
    term: &OldMachineTerm,
    load_variables: &mut BTreeSet<Variable>,
) {
    match term {
        OldMachineTerm::SharedLeaf(_) | OldMachineTerm::PureApplicationCount(_) => {}
        OldMachineTerm::RetainedLiteral(_) | OldMachineTerm::RetainedVariable(_) => {}
        OldMachineTerm::MemoryLoad(_, pointer, _) => {
            collect_offset_load_variables_from_offset(&pointer.offset.clone(), load_variables);
        }
        OldMachineTerm::IntegerAddress(pointer, _) => {
            collect_offset_load_variables_from_offset(&pointer.offset.clone(), load_variables);
        }
        crate::kernel::binary_bitvector32_term!(left, right) => {
            collect_offset_load_variables_from_term(left, load_variables);
            collect_offset_load_variables_from_term(right, load_variables);
        }
        OldMachineTerm::FloatArithmetic(operation) => {
            for operand in operation.written_operands() {
                collect_offset_load_variables_from_term(operand, load_variables);
            }
        }

        cast_term!(Int64From32, value)
        | OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            value,
            ..
        }
        | cast_term!(UInt64From32, value)
        | cast_term!(UInt32From64, value)
        | cast_term!(Int64FromUInt32, value)
        | cast_term!(UInt64FromInt32, value)
        | cast_term!(UInt64FromInt64, value) => {
            collect_offset_load_variables_from_term(value, load_variables);
        }
        OldMachineTerm::RetainedUnary(unary) => {
            let value = unary.written_child();
            collect_offset_load_variables_from_term(value, load_variables);
        }
        crate::kernel::binary_wide_term!(left, right) => {
            collect_offset_load_variables_from_term(left, load_variables);
            collect_offset_load_variables_from_term(right, load_variables);
        }
        OldMachineTerm::If {
            condition: _,
            then_term,
            else_term,
        } => {
            collect_offset_load_variables_from_term(then_term, load_variables);
            collect_offset_load_variables_from_term(else_term, load_variables);
        }
        OldMachineTerm::RangeFold { .. }
        | OldMachineTerm::PureFunctionApplication { .. }
        | OldMachineTerm::ClickFunctionApplication { .. }
        | OldMachineTerm::AlgebraicMatch { .. }
        | OldMachineTerm::BoolCast { .. }
        | OldMachineTerm::IntegerToMachine { .. } => {}
    }
}

fn collect_offset_load_variables_from_offset(
    offset: &AddressOffset,
    load_variables: &mut BTreeSet<Variable>,
) {
    match offset.view() {
        OffsetView::Constant(_) | OffsetView::Variable(_) => {}
        OffsetView::Add(left, right) => {
            collect_offset_load_variables_from_offset(left, load_variables);
            collect_offset_load_variables_from_offset(right, load_variables);
        }
        OffsetView::Int32Scaled { index: value, .. }
        | OffsetView::Int64Scaled { index: value, .. } => {
            assert_scaled_index_free_of_raw_loads(value.structural_value(), load_variables);
        }
    }
}

/// Inside an `Int32Scaled` value no load term may appear; load variables
/// are recorded for the defining-fact check.
fn assert_scaled_index_free_of_raw_loads(
    term: &OldMachineTerm,
    load_variables: &mut BTreeSet<Variable>,
) {
    match term {
        OldMachineTerm::SharedLeaf(_) | OldMachineTerm::PureApplicationCount(_) => {}
        OldMachineTerm::RetainedLiteral(_) => {}
        OldMachineTerm::RetainedVariable(variable) => {
            let variable = variable.variable();
            if crate::kernel::is_load_variable(variable) {
                load_variables.insert(*variable);
            }
        }
        OldMachineTerm::MemoryLoad(_, _, _) => {
            panic!("production pointer offset contains a raw memory load: {term:?}")
        }
        OldMachineTerm::IntegerAddress(pointer, _) => {
            for value in pointer.offset.native_scaled_values_for_output() {
                assert_scaled_index_free_of_raw_loads(value, load_variables);
            }
        }
        crate::kernel::binary_bitvector32_term!(left, right) => {
            assert_scaled_index_free_of_raw_loads(left, load_variables);
            assert_scaled_index_free_of_raw_loads(right, load_variables);
        }
        cast_term!(Int64From32, value)
        | OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            value,
            ..
        }
        | cast_term!(UInt64From32, value)
        | cast_term!(UInt32From64, value)
        | cast_term!(Int64FromUInt32, value)
        | cast_term!(UInt64FromInt32, value)
        | cast_term!(UInt64FromInt64, value) => {
            assert_scaled_index_free_of_raw_loads(value, load_variables);
        }
        OldMachineTerm::RetainedUnary(unary) => {
            let value = unary.written_child();
            assert_scaled_index_free_of_raw_loads(value, load_variables);
        }
        crate::kernel::binary_wide_term!(left, right) => {
            assert_scaled_index_free_of_raw_loads(left, load_variables);
            assert_scaled_index_free_of_raw_loads(right, load_variables);
        }
        OldMachineTerm::FloatArithmetic(operation) => {
            for operand in operation.written_operands() {
                assert_scaled_index_free_of_raw_loads(operand, load_variables);
            }
        }

        OldMachineTerm::If {
            condition: _,
            then_term,
            else_term,
        } => {
            assert_scaled_index_free_of_raw_loads(then_term, load_variables);
            assert_scaled_index_free_of_raw_loads(else_term, load_variables);
        }
        OldMachineTerm::RangeFold { .. }
        | OldMachineTerm::PureFunctionApplication { .. }
        | OldMachineTerm::ClickFunctionApplication { .. }
        | OldMachineTerm::AlgebraicMatch { .. }
        | OldMachineTerm::BoolCast { .. }
        | OldMachineTerm::IntegerToMachine { .. } => {}
    }
}

/// Every load variable selected into an offset must carry its exact
/// defining fact in the path's emitted facts.
fn assert_load_variables_have_defining_facts(
    load_variables: &BTreeSet<Variable>,
    facts: &(impl ExecutionFactSource + ?Sized),
) {
    for load_variable in load_variables {
        let defined = facts.fact_iter().any(|fact| {
            crate::kernel::is_load_variable_defining_fact(&fact.proposition)
                && matches!(&fact.proposition(), condition_source_0 @ Proposition::ConditionIs(_, true) if matches!(condition_source_0.written_machine_comparison(), Some((MachineIntegerType::Int32, CompareRelation::Equal, [left, _], _)) if (left.written_variable() == Some(load_variable))))
        });
        assert!(
            defined,
            "load variable {load_variable:?} has no defining fact in the emitted facts"
        );
    }
}

/// The loaded-array-index half of the representation invariant: the index
/// `*len_ptr` of `data + *len_ptr` is a load variable in the resulting
/// offset (never a raw load), and the registry associates the load variable
/// with its opaque cell. The defining equation is a tautology of the canonical
/// model, so the operand merge drops it from the path facts; the registry, not
/// the fact stream, is what ties a load variable to its cell.
#[test]
fn index_loaded_from_an_opaque_cell_takes_a_canonical_offset() {
    let len_cell = Address::new("len".into(), AddressOffset::constant(0));
    let data = Address::new("data".into(), AddressOffset::constant(0));
    let memory = SymbolicMemory::new()
        .with_block("len", 4)
        .with_block("data", 64);
    let state = ExecutionState::new()
        .with_local("len_ptr", ProgramValue::pointer(len_cell.clone()))
        .with_local("data", ProgramValue::pointer(data))
        .with_memory(memory)
        .with_resource_context(view_memory_context(len_cell.clone(), 0, 1));
    let statement = program_return(crate::kernel::program_expression::add(
        crate::kernel::program_expression::variable("data"),
        crate::kernel::program_expression::typed_load(
            crate::kernel::program_expression::variable("len_ptr"),
            ProgramType::Int32,
        ),
    ));
    let execution =
        prove_symbolic_program_execution_paths(state, statement, PureFactContext::new());

    assert!(!execution.paths().is_empty());
    let mut saw_a_canonical_offset = false;
    for path in execution.paths() {
        let Proposition::ProgramStatementVerifies { outcome, .. } =
            path.theorem().proposition().peel_implications()
        else {
            panic!("execution should prove a statement judgment");
        };
        let StatementOutcome::Return { value, .. } = outcome else {
            continue;
        };
        let ProgramValue::Pointer(pointer) = value.clone().into_native() else {
            panic!("indexing should return a pointer");
        };
        for index in pointer.offset.native_scaled_values_for_output() {
            let OldMachineTerm::MemoryLoad(_, address, kind) = index else {
                panic!("the produced index must retain its structural read");
            };
            assert_eq!(address.as_ref(), &len_cell);
            assert_eq!(*kind, crate::kernel::LoadKind::Int32);
            saw_a_canonical_offset = true;
        }
    }
    assert!(saw_a_canonical_offset, "the loaded index must be retained");
}

/// A pointer loaded from an opaque cell is named by its own read: the
/// value decodes to the cell it was read from, and no raw load enters its
/// offset.
#[test]
fn pointer_loaded_from_an_opaque_cell_is_named_by_its_read() {
    let cell = Address::new("pp".into(), AddressOffset::constant(0));
    let memory = SymbolicMemory::new().with_block("pp", 4);
    let state = ExecutionState::new()
        .with_local("pp", ProgramValue::pointer(cell.clone()))
        .with_memory(memory)
        .with_resource_context(view_memory_context(cell.clone(), 0, 1));
    let statement = program_return(crate::kernel::program_expression::typed_load(
        crate::kernel::program_expression::variable("pp"),
        ProgramType::Int32Pointer,
    ));
    let execution =
        prove_symbolic_program_execution_paths(state, statement, PureFactContext::new());

    assert!(!execution.paths().is_empty());
    let mut saw_a_named_read = false;
    for path in execution.paths() {
        let Proposition::ProgramStatementVerifies { outcome, .. } = path.theorem().proposition()
        else {
            panic!("execution should prove a statement judgment");
        };
        let StatementOutcome::Return { value, .. } = outcome else {
            continue;
        };
        let mut load_variables = BTreeSet::new();
        collect_offset_load_variables_from_value(&value.native(), &mut load_variables);
        assert_load_variables_have_defining_facts(&load_variables, &path.execution_facts());
        if let ProgramValue::Pointer(pointer) = value.clone().into_native()
            && let Some(read) = pointer.address().as_loaded_value()
        {
            assert_eq!(read.defining_address, cell);
            assert_eq!(read.displacement, AddressOffset::constant(0));
            saw_a_named_read = true;
        }
    }
    assert!(
        saw_a_named_read,
        "the loaded pointer should be named by its read of the cell"
    );
}

// --- canonical form: determinism and idempotence --------------------------

fn unresolved_canonicalization_test_load() -> KernelTerm {
    let memory = SymbolicMemory::new().with_block("canonical-shapes", 8);
    int32_read(
        ProgramPoint::at(&intern_memory(memory)),
        Address::new("canonical-shapes".into(), AddressOffset::constant(0)),
    )
}

#[test]
fn canonical_root_is_idempotent_for_every_term_shape() {
    use MachineBinaryOp::*;
    use MachineIntegerType::{Int32, Int64, UInt32, UInt64};

    let _session = crate::kernel::VerificationSession::enter();
    let load = unresolved_canonicalization_test_load();
    let three = int32_literal(3);
    let mut terms = vec![
        three.clone(),
        int64_literal(3),
        uint64_literal(3),
        int32_variable(30_001),
        machine_if(
            &root_condition::int32_equal(load.clone(), three.clone()),
            load.clone(),
            three.clone(),
        ),
        int32_range_fold(
            Variable(30_002),
            Variable(30_003),
            [load.clone(), three.clone(), load.clone(), load.clone()],
        ),
        word_call(Int32, "canonical_shapes", vec![load.clone(), three]),
        load.clone(),
    ];
    for spelling in [
        MachineCastSpelling::Int64From32,
        MachineCastSpelling::UInt64From32,
        MachineCastSpelling::UInt32From64,
        MachineCastSpelling::Int64FromUInt32,
        MachineCastSpelling::UInt64FromInt32,
        MachineCastSpelling::UInt64FromInt64,
    ] {
        terms.push(legacy_cast(spelling, load.clone()));
    }
    for format in [Int32, UInt32, Int64, UInt64] {
        let operand = load.with_machine_observation_type(format);
        terms.push(KernelTerm::machine_unary_shared(
            format,
            MachineUnaryOp::BitwiseNot,
            operand.clone(),
        ));
        for operation in [
            Add, Subtract, Multiply, Divide, Remainder, ShiftLeft, ShiftRight, BitwiseAnd,
            BitwiseOr, BitwiseXor,
        ] {
            terms.push(binary(
                format,
                operation,
                operand.clone(),
                machine_literal(format, 3),
            ));
        }
    }
    for term in terms {
        let once = canonical_root(&term);
        assert_eq!(
            canonical_root(&once),
            once,
            "canonicalization changed the second time for {term:?}"
        );
    }
}

#[test]
fn canonical_root_is_idempotent_at_multiple_term_depths() {
    let mut samples = Vec::new();
    for target_depth in [1_usize, 8, 32, 96, 256] {
        let mut term = unresolved_canonicalization_test_load();
        for depth in 0..target_depth {
            let guard = root_condition::int32_equal(term, int32_literal(depth as u32));
            term = binary_root!(
                Int32,
                Add,
                machine_if(
                    &guard,
                    unresolved_canonicalization_test_load(),
                    int32_literal(depth as u32 + 1)
                ),
                int32_literal(depth as u32 + 2),
            );
        }
        crate::kernel::memory_history::reset_atomic_canonicalization_term_visits();
        let once = canonical_root(&term);
        let atomic_visits = crate::kernel::memory_history::atomic_canonicalization_term_visits();
        let root_visits = crate::kernel::memory_history::root_canonicalization_visits();
        assert!(atomic_visits <= 7 * target_depth + 2);
        assert!(root_visits <= 7 * target_depth + 2);
        samples.push((target_depth, atomic_visits, root_visits));
        assert_eq!(
            canonical_root(&once),
            once,
            "canonicalization was not idempotent at depth {target_depth}",
        );
    }
    assert!(samples[4].1 <= 260 * samples[0].1);
    assert!(samples[4].2 <= 260 * samples[0].2);
    eprintln!("canonical term depth work: {samples:?}");
}

#[test]
fn canonical_root_is_independent_of_contextual_equalities() {
    let term = int32_var(Variable(30_004));
    let canonical = canonical_root(&term);
    let equal_to_one = PureFactContext::new().assume_condition_field(
        crate::kernel::StoredConditionTerm::written_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            [view(&term), view(&int32_literal(1))],
        ),
        true,
    );
    let equal_to_two = PureFactContext::new().assume_condition_field(
        crate::kernel::StoredConditionTerm::written_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            [view(&term), view(&int32_literal(2))],
        ),
        true,
    );

    let equals = |value| {
        Proposition::condition_is(
            root_condition::int32_equal(term.clone(), int32_literal(value)),
            true,
        )
    };
    assert!(
        crate::kernel::search::ProofSearch::derive_proposition(&(equal_to_one), &equals(1))
            .is_some()
    );
    assert!(
        crate::kernel::search::ProofSearch::derive_proposition(&(equal_to_two), &equals(2))
            .is_some()
    );
    assert_eq!(canonical_root(&term), canonical);
    assert_eq!(canonical, term);
}

#[test]
fn atomic_canonicalization_reaches_loads_in_every_condition_region() {
    let pointer = Address::new("condition-cells".into(), AddressOffset::constant(0));
    let memory = SymbolicMemory::new()
        .with_block("condition-cells", 4)
        .store(
            pointer.clone(),
            crate::kernel::test_terms::int32_literal_value(7),
        );
    let load = int32_read(
        ProgramPoint::at(&(crate::kernel::intern_memory(memory))),
        pointer,
    );
    let one = int32_literal(1);
    let guard = crate::kernel::StoredConditionTerm::written_overflow(
        MachineIntegerType::Int32,
        OverflowOperation::Add,
        [&load, &one].map(view),
    );
    let overflow = machine_if(&guard, int32_literal(2), int32_literal(3));
    let offset = scaled_int32_node(load.clone(), 4);
    let pointer_offset = machine_if(
        &StoredConditionTerm::written_offset_equal(&offset, &AddressOffset::constant(28)),
        int32_literal(4),
        int32_literal(5),
    );
    fn structural_guard(root: &KernelTerm) -> KernelTerm {
        let canonical = crate::kernel::memory_history::structural_root(root);
        let crate::kernel::KernelTermNode::If {
            arguments: [guard, _, _],
        } = canonical.node()
        else {
            panic!("expected conditional term");
        };
        guard.clone()
    }
    let guard = structural_guard(&overflow);
    let (format, operation, [left, right]) = crate::kernel::BooleanOperandView::Shared(&guard)
        .overflow()
        .unwrap();
    assert_eq!(format, MachineIntegerType::Int32);
    assert_eq!(operation, OverflowOperation::Add);
    assert_eq!(left.word32_constant(), Some(7));
    assert_eq!(right.word32_constant(), Some(1));

    let guard = structural_guard(&pointer_offset);
    assert!(matches!(
        crate::kernel::BooleanOperandView::Shared(&guard).written_offset_operands(),
        Some([left, _]) if left == &offset
    ));
}

#[test]
fn shared_offsets_retain_state_identity_through_canonicalization() {
    let pointer = Address::new("cells".into(), AddressOffset::constant(0));
    let base = SymbolicMemory::new().with_block("cells", 4);
    let drifted = base.clone().with_block("unrelated", 4);
    let scaled = |memory: SymbolicMemory| {
        scaled_int32_node(
            int32_read(
                ProgramPoint::at(&(crate::kernel::intern_memory(memory))),
                pointer.clone(),
            ),
            4,
        )
    };

    // Equal contents at different states do not make identical terms.
    assert!(!crate::kernel::offsets_have_same_canonical_form(
        &(scaled(base.clone())).clone(),
        &scaled(drifted).clone(),
    ));
    let retained = crate::kernel::eval::canonical_offset_term(&(scaled(base.clone())).clone());
    assert_eq!(retained, scaled(base.clone()));
    // Distinct cells stay distinct.
    let other = Address::new("cells".into(), AddressOffset::constant(4));
    let other_scaled = scaled_int32_node(
        int32_read(
            ProgramPoint::at(&(crate::kernel::intern_memory(base.clone()))),
            other,
        ),
        4,
    );
    assert!(!crate::kernel::offsets_have_same_canonical_form(
        &scaled(base).clone(),
        &other_scaled.clone(),
    ));
}

#[test]
fn canonical_offset_equality_keeps_its_raw_spelling_after_offsets_fold() {
    use crate::kernel::{KernelTerm, OffsetTree, StoredConditionTerm};
    let _session = crate::kernel::VerificationSession::enter();
    let sum = AddressOffset::raw_add(AddressOffset::constant(2), AddressOffset::constant(3));
    let five = AddressOffset::constant(5).into_shared();
    let raw = KernelTerm::address_offset_equal_raw([sum.into_shared(), five.clone()]);
    let expected = KernelTerm::address_offset_equal_raw([five.clone(), five]);
    for truth in [true, false] {
        let source =
            Proposition::condition_is(StoredConditionTerm::from_root(raw.clone()).unwrap(), truth);
        let Proposition::ConditionIs(result, polarity) =
            crate::kernel::canonical_condition_fact(&source)
        else {
            panic!("expected an offset equality")
        };
        assert_eq!(result.root(), Some(&expected));
        assert_eq!(polarity, truth);
        assert!(!raw.has_cached_native_argument());
        assert!(!expected.has_cached_native_argument());
    }
}

#[test]
fn canonical_offset_term_is_complete_and_idempotent_at_multiple_depths() {
    for depth in [64, 128, 256] {
        let read = unresolved_canonicalization_test_load();
        let mut offset = scaled_int32_node(read.clone(), 4);
        for _ in 0..depth {
            offset = AddressOffset::raw_add(offset, AddressOffset::constant(1));
        }

        let canonical = crate::kernel::eval::canonical_offset_term(&offset.clone());
        assert_eq!(
            crate::kernel::eval::canonical_offset_term(&canonical),
            canonical,
            "offset canonicalization was not idempotent at depth {depth}",
        );
        let canonical = canonical.clone();
        let mut leaf = &canonical;
        while let crate::kernel::OffsetView::Add(left, _) = leaf.view() {
            leaf = left;
        }
        assert!(
            matches!(leaf.view(),
                crate::kernel::OffsetView::Int32Scaled { index: value, .. }
                    if value.operand_view_preserving_casts().same_written_cell(view(&read))
            ),
            "the deepest scaled index should retain its read at depth {depth}: {leaf:?}",
        );
    }
}

#[test]
fn pointer_offset_add_coalesces_nested_constant_displacements() {
    let base = scaled_int32_node(int32_var(Variable(17)), 4);
    let nested = AddressOffset::add(
        AddressOffset::add(base.clone(), AddressOffset::constant(4)),
        AddressOffset::constant(4),
    );
    let flat = AddressOffset::add(base, AddressOffset::constant(8));

    assert_eq!(nested, flat);
}

#[test]
fn load_variables_are_congruent_through_ground_index_equalities() {
    // `data[index]` with `index == 0` in scope is the cell `data[0]`: the
    // two structural reads retain different addresses. Congruence in the
    // equality graph identifies them only with the required index equality.
    let memory = crate::kernel::intern_memory(SymbolicMemory::new().with_block("data", 8));
    let index = int32_var(Variable(7));
    let indexed = int32_read(
        ProgramPoint::at(&memory),
        Address::new("data".into(), scaled_int32_node(index.clone(), 4)),
    );
    let first = int32_read(
        ProgramPoint::at(&memory),
        Address::new("data".into(), AddressOffset::constant(0)),
    );
    let indexed_load_variable = canonical_root(&indexed);
    let first_load_variable = canonical_root(&first);
    assert_ne!(
        indexed_load_variable, first_load_variable,
        "distinct addresses take distinct load variables"
    );

    let without_index_fact = PureFactContext::new();
    assert!(
        !without_index_fact.int32_values_known_equal_views(
            view(&indexed_load_variable),
            view(&first_load_variable)
        )
    );

    let with_index_fact = PureFactContext::new()
        .assume_condition_field(root_condition::int32_equal(index, int32_literal(0)), true);
    assert!(
        !with_index_fact.int32_values_known_equal_views(
            view(&indexed_load_variable),
            view(&first_load_variable)
        )
    );
    let goal = Proposition::condition_is(
        root_condition::int32_equal(indexed_load_variable.clone(), first_load_variable.clone()),
        true,
    );
    let derivation =
        crate::kernel::search::ProofSearch::derive_proposition(&(with_index_fact), &goal)
            .expect("the explicit load-address congruence should derive the equality");
    assert!(derivation.check(&with_index_fact));
    assert!(!derivation.check(&without_index_fact));
    // A different constant index selects a different cell.
    let other = PureFactContext::new().assume_condition_field(
        root_condition::int32_equal(int32_var(Variable(7)), int32_literal(1)),
        true,
    );
    assert!(crate::kernel::search::ProofSearch::derive_proposition(&(other), &goal).is_none());

    let other_epoch = crate::kernel::intern_memory(memory.as_ref().clone().with_call_memory_havoc(
        Variable(8),
        &[crate::kernel::test_terms::int32_literal_range(
            Address::new("data".into(), AddressOffset::constant(0)),
            0,
            1,
        )],
        &PureFactContext::new(),
        None,
    ));
    let other_epoch_load = canonical_root(&int32_read(
        ProgramPoint::at(&other_epoch),
        Address::new("data".into(), AddressOffset::constant(0)),
    ));
    let other_epoch_goal = Proposition::condition_is(
        root_condition::int32_equal(indexed_load_variable.clone(), other_epoch_load),
        true,
    );
    assert!(
        crate::kernel::search::ProofSearch::derive_proposition(
            &(with_index_fact),
            &other_epoch_goal
        )
        .is_none()
    );

    let other_block_load = canonical_root(&int32_read(
        ProgramPoint::at(&memory),
        Address::new("other-data".into(), AddressOffset::constant(0)),
    ));
    let other_block_goal = Proposition::condition_is(
        root_condition::int32_equal(indexed_load_variable, other_block_load),
        true,
    );
    assert!(
        crate::kernel::search::ProofSearch::derive_proposition(
            &(with_index_fact),
            &other_block_goal
        )
        .is_none()
    );
}

#[test]
fn substitution_reaches_through_a_load_variable_with_a_bound_index() {
    let memory = intern_memory(SymbolicMemory::new().with_block("p", 12));
    let bound = Variable(3_000_000);
    let cell = |offset: AddressOffset| {
        crate::kernel::eval::canonical_root(&int32_read(
            ProgramPoint::at(&memory),
            Address::new("p".into(), offset),
        ))
    };
    let indexed = cell(scaled_int32_node(int32_var(bound), 4));
    assert!(matches!(
        indexed.node(),
        crate::kernel::KernelTermNode::MemoryLoad { .. }
    ));
    let zero = int32_literal(0);
    assert_eq!(
        substitute_word(&indexed, bound, &zero),
        cell(AddressOffset::constant(0))
    );
    assert_eq!(
        substitute_word(&indexed, Variable(3_000_001), &zero),
        indexed
    );
}

#[test]
fn load_variables_compare_as_loads_under_bounds_pinned_indices() {
    // `p[j]` and `p[2]` are one cell when `j <= 2` and `not (j < 2)`: no
    // recorded equality mentions the index, so the comparison must view the
    // load variables as their loads and decide the addresses from bounds.
    let memory = crate::kernel::intern_memory(SymbolicMemory::new().with_block("p", 12));
    let j = int32_var(Variable(7));
    let cell = |offset: AddressOffset| {
        canonical_root(&int32_read(
            ProgramPoint::at(&memory),
            Address::new("p".into(), offset),
        ))
    };
    let indexed = cell(scaled_int32_node(j.clone(), 4));
    let third = cell(AddressOffset::constant(8));
    assert_ne!(indexed, third);
    // The index is a free variable of the load variable's denotation.
    let mut variables = BTreeSet::new();
    crate::kernel::reasoning::collect_operand_bitvector_variables(view(&indexed), &mut variables);
    assert!(variables.contains(&Variable(7)));

    let pinned = PureFactContext::new()
        .assume_condition_field(
            root_condition::signed_less_equal(j.clone(), int32_literal(2)),
            true,
        )
        .assume_condition_field(
            root_condition::signed_less_than(j.clone(), int32_literal(2)),
            false,
        );
    assert!(pinned.bitvector_terms_proven_equal(&indexed, &third));
    assert!(!PureFactContext::new().bitvector_terms_proven_equal(&indexed, &third));
}

#[test]
fn load_variable_free_variables_exclude_its_state_cells() {
    // A load variable over a state whose cells mention a loop counter: the
    // load's point fixes the state, so the counter is not free in it; only
    // its address's variables are (`design/point-named-reads.md`, 4g).
    // Substitution keeps the point and rewrites only the address.
    let counter = Variable(11);
    let written = SymbolicMemory::new().with_block("p", 12).store(
        Address::new("p".into(), scaled_int32_node(int32_var(counter), 4)),
        crate::kernel::test_terms::int32_literal_value(5),
    );
    let load_variable = canonical_root(&int32_read(
        ProgramPoint::at(&intern_memory(written)),
        Address::new("p".into(), AddressOffset::constant(8)),
    ));
    assert!(matches!(
        load_variable.node(),
        crate::kernel::KernelTermNode::MemoryLoad { .. }
    ));
    let mut variables = BTreeSet::new();
    crate::kernel::reasoning::collect_operand_bitvector_variables(
        view(&load_variable),
        &mut variables,
    );
    assert!(!variables.contains(&counter));
}

#[test]
fn symbolic_memory_block_sizes_are_free_and_substitutable() {
    let size_variable = Variable(12_345);
    let block = AddressBase::Concrete("symbolic-size".to_string());
    let memory = SymbolicMemory {
        construction: None,
        pending_steps: None,
        retains_written_cells: false,
        blocks: std::sync::Arc::new(MemoryBlocks::from_iter([(
            block.clone(),
            MemoryBlock::with_symbolic_size(AllocationSize::int32(old_word(&int32_var(
                size_variable,
            )))),
        )])),
        cells: std::sync::Arc::default(),
        union_cells: std::sync::Arc::default(),
        forgotten: std::sync::Arc::default(),
        heap: std::sync::Arc::new(HeapMemory::default()),
    };

    let mut variables = BTreeSet::new();
    crate::kernel::reasoning::collect_memory_bitvector_variables(&memory, &mut variables);
    assert_eq!(variables, BTreeSet::from([size_variable]));

    let substituted = crate::kernel::reasoning::substitute_bitvector_variable_in_memory(
        &memory,
        size_variable,
        &int32_literal(24),
    );
    assert_eq!(
        substituted.blocks.get(&block).map(MemoryBlock::size),
        Some(&old_word(&int32_literal(24))),
    );
}

/// A state DAG `depth` levels deep: each level's state is reachable
/// through two distinct cells of the level above, so a rewrite that follows
/// structure instead of state identity visits `2^depth` states while the
/// DAG holds `depth` of them. This is the shape a proof builds when each
/// `unfold` names the cells it exposes and the C then loads through them, one
/// nesting level per unfolded child.
fn nested_state_load(depth: usize) -> KernelTerm {
    nested_state_load_named(depth, |load| load)
}

/// [`nested_state_load`] with each cell holding `name(load)`: the load
/// itself, or the load variable that names it.
fn nested_state_load_named(
    depth: usize,
    name: impl Fn(OldMachineTerm) -> OldMachineTerm,
) -> KernelTerm {
    let block = AddressBase::Concrete("retained_state-chain".to_string());
    let at = |offset: i64| Address::new(block.clone(), AddressOffset::constant(offset));
    let blocks = std::sync::Arc::new(MemoryBlocks::from_iter([(
        block.clone(),
        MemoryBlock::with_symbolic_size(AllocationSize::int32(old_word(&int32_literal(
            8 * depth as u32 + 16,
        )))),
    )]));
    let level_memory = |cells| SymbolicMemory {
        construction: None,
        pending_steps: None,
        retains_written_cells: false,
        blocks: blocks.clone(),
        cells: std::sync::Arc::new(cells),
        union_cells: std::sync::Arc::default(),
        forgotten: std::sync::Arc::default(),
        heap: std::sync::Arc::new(HeapMemory::default()),
    };

    let mut memory = level_memory(CellStore::new());
    for level in 0..depth {
        let offset = 8 * level as i64;
        let load = int32_read(
            ProgramPoint::at(&(crate::kernel::intern_memory(memory))),
            at(offset),
        );
        let load = name(old_word(&load));
        memory = level_memory(CellStore::from_iter([
            (at(offset), int32_value(load.clone())),
            (at(offset + 4), int32_value(load)),
        ]));
    }
    int32_read(
        ProgramPoint::at(&(crate::kernel::intern_memory(memory))),
        at(8 * depth as i64),
    )
}

/// A live memory's variables read from its interned counts are exactly the
/// variables a walk of its every entry finds, through stores, a seeded run,
/// a store into the run and a store that brings back an overwritten value.
#[test]
fn a_live_memorys_counted_variables_are_its_walked_variables() {
    let block = AddressBase::Symbolic(Variable(7_950_000));
    let at = |offset: i64| {
        Address::new(
            block.clone(),
            AddressOffset::add(
                AddressOffset::variable(Variable(7_950_001)),
                AddressOffset::constant(offset),
            ),
        )
    };
    let value = |variable: u64| crate::kernel::test_terms::int32_variable_value(variable);
    let source =
        crate::kernel::intern_memory(SymbolicMemory::new().with_block("counted-source", 64));
    let mut memory = SymbolicMemory::new();
    let mut states = Vec::new();
    for (offset, variable) in [(0, 7_950_010), (4, 7_950_011)] {
        memory = memory.store(at(offset), value(variable));
        states.push(memory.clone());
    }
    memory = memory.with_seeded_cells(at(8), 4, ProgramType::Int32, 0, 1_000, source);
    states.push(memory.clone());
    for (offset, variable) in [(16, 7_950_012), (0, 7_950_013), (0, 7_950_010)] {
        memory = memory.store(at(offset), value(variable));
        states.push(memory.clone());
    }
    crate::kernel::reasoning::variable_collection::clear_shared_memory_variables();
    for (step, state) in states.iter().enumerate() {
        assert!(
            crate::kernel::primitives::interned_storage_of(state).is_some(),
            "step {step}: a derived memory carries its interned storage"
        );
        let mut counted = BTreeSet::new();
        crate::kernel::reasoning::collect_memory_bitvector_variables(state, &mut counted);
        let mut walked = BTreeSet::new();
        crate::kernel::reasoning::variable_collection::collect_memory_bitvector_variables_whole(
            state,
            &mut walked,
        );
        assert_eq!(counted, walked, "step {step}");
    }
}

// --- a scaled index is one atom whole ---------------------------------------
// See `mdtests/a_converted_unsigned_index_sum_is_not_split.md`.

/// `Int32Scaled { i + c }` is `sext(i + c) * w`, not `sext(i) * w + c * w`:
/// the split keeps a non-constant scaled index whole, and only a constant
/// scaled index (at its signed value) or a `Constant` summand joins the shift.
#[test]
fn a_scaled_index_sum_is_one_atom_and_a_constant_index_is_a_shift() {
    let u = int32_var(Variable(7_960_000));
    let scaled = |value: KernelTerm| scaled_int32_node(value, 4);
    let wrapping = scaled(int32_binary(
        crate::kernel::MachineBinaryOp::Add,
        u.clone(),
        int32_literal(0x8000_0000),
    ));
    let offset = AddressOffset::raw_add(wrapping.clone(), AddressOffset::constant(8));
    assert_eq!(
        crate::kernel::reasoning::offset_atoms_and_constant(&offset.clone()),
        (vec![wrapping], 8),
        "the sum inside the scaled index stays one atom"
    );
    assert_eq!(
        crate::kernel::reasoning::offset_atoms_and_constant(
            &(scaled(int32_literal((-3i32) as u32))).clone()
        ),
        (Vec::new(), -12),
        "a constant scaled index is its signed value times the width"
    );
}

/// A run of eight `int32` slots and a store at `a[w]` whose word `w` is
/// `u + 2^31`, bounded to `0 <= w < 8`. The split read the store as the atom
/// `u` (interval `[INT_MIN, INT_MAX]`) plus `INT_MIN` elements, whose whole
/// window lies below the run, and kept every slot; `w` may be any element.
/// The signed neighbour `i + 1`, bounded by its own facts, still places the
/// store off element 0.
#[test]
fn a_store_through_a_wrapping_index_sum_is_placed_by_the_word_itself() {
    use crate::kernel::primitives::{AliasCandidates, SlotSet};
    let block = AddressBase::Symbolic(Variable(7_960_100));
    let source = crate::kernel::intern_memory(SymbolicMemory::new().with_block("wrap-source", 64));
    let base = Address::new(block.clone(), AddressOffset::constant(0));
    let memory = SymbolicMemory::new().with_seeded_cells(base, 4, ProgramType::Int32, 0, 8, source);
    let run = memory
        .cells
        .candidate_runs(&AliasCandidates::of_block(&block))
        .next()
        .expect("the seeded run")
        .clone();
    let bounded = |word: &KernelTerm, low: u32| {
        PureFactContext::new()
            .assume_condition_field(
                root_condition::signed_less_equal(int32_literal(low), word.clone()),
                true,
            )
            .assume_condition_field(
                root_condition::signed_less_than(word.clone(), int32_literal(8)),
                true,
            )
    };
    let store_at =
        |word: &KernelTerm| Address::new(block.clone(), scaled_int32_node(word.clone(), 4));

    let wrapping = int32_binary(
        crate::kernel::MachineBinaryOp::Add,
        int32_var(Variable(7_960_101)),
        int32_literal(0x8000_0000),
    );
    let (kept, _) = crate::kernel::reasoning::run_slots_kept_by_store(
        &run,
        &store_at(&wrapping),
        4,
        &bounded(&wrapping, 0),
    );
    assert_eq!(
        kept,
        SlotSet::Except(0, 8),
        "all possibly written slots are forgotten"
    );

    let neighbour = int32_binary(
        crate::kernel::MachineBinaryOp::Add,
        int32_var(Variable(7_960_102)),
        int32_literal(1),
    );
    let (kept, _) = crate::kernel::reasoning::run_slots_kept_by_store(
        &run,
        &store_at(&neighbour),
        4,
        &bounded(&neighbour, 1),
    );
    assert_eq!(
        kept,
        SlotSet::Except(1, 8),
        "element 0 is kept by the bound"
    );
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/tests/canonicalization_tests.rs");
}
