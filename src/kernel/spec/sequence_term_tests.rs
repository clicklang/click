use super::*;
use crate::kernel::VerificationSession;
use crate::kernel::test_terms as roots;

fn singleton(value: u32) -> SequenceTerm {
    SequenceTerm::fixture(
        Some(ProgramType::Int32),
        SequenceTermNode::Literal(vec![int32(value)].into()),
    )
}

#[test]
fn integer_sequence_equality_has_linear_size_and_logarithmic_depth() {
    for size in [8usize, 32, 128, 512] {
        let mut left = singleton(0);
        for value in 1..size {
            left = SequenceTerm::concatenate(left, singleton(value as u32), false).unwrap();
        }
        let right = SequenceTerm::fixture(
            Some(ProgramType::Int32),
            SequenceTermNode::Literal(
                (0..size)
                    .map(|n| int32(n as u32))
                    .collect::<Vec<_>>()
                    .into(),
            ),
        );
        let equality = finite_sequence_equality(&left, &right);
        let mut pending = vec![(&equality, 0)];
        let mut nodes = 0;
        let mut depth = 0;
        while let Some((proposition, current_depth)) = pending.pop() {
            nodes += 1;
            depth = depth.max(current_depth);
            if let Proposition::And(left, right) = proposition {
                pending.push((left, current_depth + 1));
                pending.push((right, current_depth + 1));
            }
        }
        assert_eq!(nodes, 2 * size - 1);
        assert_eq!(depth, size.ilog2());
    }
}

#[test]
fn repeated_concatenation_shares_the_existing_root() {
    for size in [8usize, 64, 512] {
        let mut sequence = singleton(0);
        for value in 1..size {
            let previous_root = sequence.node().clone();
            sequence = SequenceTerm::concatenate(sequence, singleton(value as u32), false).unwrap();
            let SequenceTermNode::Concat(left, _) = sequence.node().as_ref() else {
                panic!("nonempty concatenation should retain a rope node");
            };
            assert!(
                std::sync::Arc::ptr_eq(left.node(), &previous_root),
                "concatenating size {value} copied the existing sequence"
            );
        }
    }
}

#[test]
fn empty_concatenation_reuses_the_nonempty_root() {
    let empty = SequenceTerm::fixture(None, SequenceTermNode::Literal(Vec::new().into()));
    let value = singleton(7);
    let root = value.node().clone();

    assert!(std::sync::Arc::ptr_eq(
        SequenceTerm::concatenate(empty.clone(), value.clone(), false)
            .unwrap()
            .node(),
        &root,
    ));
    assert!(std::sync::Arc::ptr_eq(
        SequenceTerm::concatenate(value, empty, false)
            .unwrap()
            .node(),
        &root,
    ));
}

#[test]
fn evaluated_sequence_keeps_the_existing_program_producer() {
    let _session = crate::kernel::VerificationSession::enter();
    let atom = KernelTerm::variable(KernelType::Program(ProgramType::UInt32), Variable(10993401));
    let root = KernelTerm::machine_binary_shared(
        MachineIntegerType::UInt32,
        MachineBinaryOp::Add,
        [atom.clone(), atom],
    );
    let state =
        ExecutionState::new().with_retained_local("word", ExecutionValue::Shared(root.clone()));
    let expression = SpecSequenceExpression::Literal(vec![SpecExpression::ProgramExpression(
        ProgramExpression::Variable("word".into()),
    )]);
    let mut execution = ExecutionBudget::default();
    let exports = KernelTermExport::machine_export_count();
    let paths = evaluate_spec_sequence_at_state_in(
        SpecScope::new(&state, None, &NO_ALGEBRAIC_BINDINGS),
        &expression,
        &PureFactContext::new(),
        &mut SpecEvaluation::logical(&mut execution),
        false,
    )
    .unwrap();
    assert_eq!(paths.len(), 1);
    let SequenceTermNode::Literal(values) = paths[0].value.node().as_ref() else {
        panic!("literal sequence")
    };
    assert_eq!(values.retained_value(0).unwrap().shared(), Some(&root));
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert!(!root.has_cached_native_argument());
}

#[test]
fn sequence_native_identity_order_hash_and_debug_are_unchanged() {
    use std::hash::{Hash, Hasher};
    let _session = VerificationSession::enter();
    let word = roots::uint32_var(Variable(10993402));
    let call = |argument| {
        roots::uint32_value(roots::click_call(
            "sequence_input",
            vec![argument],
            crate::kernel::DeclaredResultType::int32(),
        ))
    };
    let inputs = vec![
        call(PureFunctionArgument::from(ProgramValue::UInt32(
            roots::retained_uint32(word.clone()),
        ))),
        call(PureFunctionArgument::from(roots::shared_machine(
            MachineIntegerType::UInt32,
            word,
        ))),
        crate::kernel::test_terms::bool_literal_value(crate::kernel::MachineIntegerType::Int32, 2),
        crate::kernel::float32(crate::kernel::FloatWord::uint32_bits(0x7fc00123)),
        crate::kernel::float64(crate::kernel::FloatWord::uint64_bits(0x8000000000000000)),
        ProgramValue::typed_pointer(
            Address::symbolic(Variable(10993403)),
            ProgramType::Int32.ptr(),
        ),
    ];
    fn hash(value: &impl Hash) -> u64 {
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        value.hash(&mut hasher);
        hasher.finish()
    }
    for value in &inputs {
        let native: std::sync::Arc<[ProgramValue]> = vec![value.clone()].into();
        let stored = SequenceValues::from(native.clone());
        assert_eq!(hash(&native), hash(&stored));
        assert_eq!(format!("{stored:?}"), format!("{native:?}"));
        assert_eq!(stored.get(0), Some(value));
        for other in &inputs {
            let other_native: std::sync::Arc<[ProgramValue]> = vec![other.clone()].into();
            let other_stored = SequenceValues::from(other_native.clone());
            assert_eq!(stored == other_stored, native == other_native);
            assert_eq!(stored.cmp(&other_stored), native.cmp(&other_native));
        }
    }
    let native: std::sync::Arc<[ProgramValue]> = inputs.into();
    let retained = SequenceValues::from_values(native.iter().cloned().map(ExecutionValue::Native));
    assert_eq!(retained, SequenceValues::from(native.clone()));
    assert_eq!(hash(&retained), hash(&native));
}

#[test]
fn sequence_substitution_and_collection_keep_shared_producers() {
    let _session = VerificationSession::enter();
    let variable = Variable(10993404);
    let root = KernelTerm::variable(KernelType::Program(ProgramType::UInt32), variable);
    let value = Term::Sequence(SequenceTerm::fixture(
        Some(ProgramType::UInt32),
        SequenceTermNode::Literal(SequenceValues::from_values([ExecutionValue::Shared(
            root.clone(),
        )])),
    ));
    let exports = KernelTermExport::machine_export_count();
    let mut variables = BTreeSet::new();
    crate::kernel::reasoning::collect_term_bitvector_variables(&value, &mut variables);
    assert_eq!(variables, BTreeSet::from([variable]));
    let unchanged = crate::kernel::reasoning::substitute_bitvector_variable_in_term(
        &value,
        Variable(10993405),
        &crate::kernel::test_terms::int32_literal(7),
    );
    let Term::Sequence(sequence) = unchanged else {
        panic!("sequence")
    };
    let SequenceTermNode::Literal(values) = sequence.node().as_ref() else {
        panic!("literal")
    };
    assert_eq!(values.retained_value(0).unwrap().shared(), Some(&root));
    let changed = crate::kernel::reasoning::substitute_bitvector_variable_in_term(
        &value,
        variable,
        &crate::kernel::test_terms::int32_literal(7),
    );
    let Term::Sequence(sequence) = &changed else {
        panic!("sequence")
    };
    let SequenceTermNode::Literal(values) = sequence.node().as_ref() else {
        panic!("literal")
    };
    assert!(values.retained_value(0).unwrap().shared().is_some());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    let native = Term::Sequence(SequenceTerm::fixture(
        Some(ProgramType::UInt32),
        SequenceTermNode::Literal(
            vec![ProgramValue::UInt32(
                crate::kernel::RetainedUInt32::variable(variable),
            )]
            .into(),
        ),
    ));
    assert_eq!(
        changed,
        crate::kernel::reasoning::substitute_bitvector_variable_in_term(
            &native,
            variable,
            &crate::kernel::test_terms::int32_literal(7)
        )
    );
}

#[test]
fn checked_wide_sequence_equality_keeps_the_selected_read_without_native_output() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
    let address = Address::new(
        "local:wide-sequence-read".into(),
        AddressOffset::constant(0),
    );
    let state = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block(address.base.clone(), 8));
    let state = state.clone().with_memory(
        state
            .memory()
            .clone()
            .store(address.clone(), ProgramValue::uint64_literal(7)),
    );
    let point = state.program_point();
    let exact = point.clone().for_exact_read();
    let indexed = point
        .indexed_typed_version(&address, ProgramType::UInt64)
        .expect("the selected store version");
    assert_eq!(exact.read_key(), indexed.read_key());

    let sequence = |root| {
        SequenceTerm::fixture(
            Some(ProgramType::UInt64),
            SequenceTermNode::Literal(SequenceValues::from_values([ExecutionValue::Shared(root)])),
        )
    };
    let zero = KernelTerm::machine_word(format, 0);
    for point in [exact, indexed] {
        let root = roots::read_root(format, point.clone(), address.clone(), LoadKind::Bits64);
        let exports = KernelTermExport::machine_export_count();
        let [component]: [Proposition; 1] =
            finite_sequence_equalities(&sequence(root.clone()), &sequence(zero.clone()))
                .unwrap()
                .try_into()
                .unwrap();
        let Proposition::ConditionIs(condition, true) = component else {
            panic!("a positive sequence component");
        };
        let KernelTermNode::BoolCompare {
            format: MachineIntegerType::Int64,
            relation: CompareRelation::Equal,
            arguments: [left, _],
        } = condition.root().unwrap().node()
        else {
            panic!("canonical word64 equality");
        };
        let (selected, cell, kind) = MachineOperandView::Shared(left)
            .written_read_point()
            .expect("the written load");
        assert!(selected.written_read_key() == point.written_read_key());
        assert_eq!(cell, address);
        assert_eq!(kind, LoadKind::Bits64);
        let membership = Proposition::SequenceMembership {
            element: ExecutionValue::Shared(root.clone()).into(),
            sequence: sequence(zero.clone()),
        };
        for expected in [true, false] {
            assert_eq!(
                checks_retained_sequence_comparison(&membership, expected, |comparison, truth| {
                    assert_eq!(comparison.root(), condition.root());
                    assert_eq!(truth, expected);
                    true
                }),
                Some(true)
            );
        }
        assert!(!root.has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(
            condition,
            roots::root_condition::uint64_equal(
                roots::read_root(format, point.clone(), address.clone(), LoadKind::Bits64),
                roots::uint64_literal(0)
            )
        );
    }
}

#[test]
fn checked_wide_sequence_equality_preserves_word64_constructor_reductions() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
    let address = Address::symbolic(Variable(10993413));
    let shared_address =
        KernelTerm::numeric_address_term(format, &address, AddressObjectClass::NONE);
    let mask = 7;
    let shared_masked = KernelTerm::machine_binary_shared(
        format,
        MachineBinaryOp::BitwiseAnd,
        [
            shared_address.clone(),
            KernelTerm::machine_word(format, mask),
        ],
    );
    let folded = roots::uint64_binary(
        MachineBinaryOp::BitwiseAnd,
        shared_address.clone(),
        roots::uint64_literal(mask as u64),
    );
    let sequence = |root| {
        SequenceTerm::fixture(
            Some(ProgramType::UInt64),
            SequenceTermNode::Literal(SequenceValues::from_values([ExecutionValue::Shared(root)])),
        )
    };
    let zero = KernelTerm::machine_word(format, 0);
    for (shared, expected_root) in [
        (shared_address.clone(), shared_address),
        (shared_masked, folded),
        (zero.clone(), roots::uint64_literal(0)),
        (
            KernelTerm::machine_word(format, 1),
            roots::uint64_literal(1),
        ),
    ] {
        for reverse in [false, true] {
            let [left, right] = if reverse {
                [zero.clone(), shared.clone()]
            } else {
                [shared.clone(), zero.clone()]
            };
            let [expected_left, expected_right] = if reverse {
                [roots::uint64_literal(0), expected_root.clone()]
            } else {
                [expected_root.clone(), roots::uint64_literal(0)]
            };
            let expected = Proposition::condition_is(
                roots::root_condition::uint64_equal(expected_left, expected_right),
                true,
            );
            let exact = finite_sequence_equalities(&sequence(left), &sequence(right)).unwrap();
            assert_eq!(exact, [expected]);
            assert!(!shared.has_cached_native_argument());
        }
    }
}

mod scaling_tests {
    use super::*;
    include!("../../scaling_tests/kernel/spec/sequence_term_tests.rs");
}

#[test]
fn mixed_sequence_slots_keep_the_written_read_and_equality_reductions() {
    use MachineIntegerType as T;
    let _session = VerificationSession::enter();
    let base = SymbolicMemory::global_pointer("mixed-sequence-slot");
    let point = ExecutionState::new().program_point().for_exact_read();
    for format in [
        T::Int8,
        T::UInt8,
        T::Int16,
        T::UInt16,
        T::Int32,
        T::UInt32,
        T::Int64,
        T::UInt64,
    ] {
        let ty = format.program_type();
        let kind = LoadKind::of_type(ty).unwrap();
        let root =
            crate::kernel::KernelMemoryRead::at(point.clone(), &base).scalar_operand(format, kind);
        let native_read = roots::machine_value(
            format,
            roots::read_root(format, point.clone(), base.clone(), kind),
        );
        let zero = roots::machine_value(format, roots::machine_literal(format, 0));
        let sequence = |values| SequenceTerm::fixture(Some(ty), SequenceTermNode::Literal(values));
        let selected = sequence(SequenceValues::from_values([ExecutionValue::Shared(
            root.clone(),
        )]));
        let literal = sequence(SequenceValues::from(vec![zero.clone()]));
        let exports = KernelTermExport::machine_export_count();
        for (lhs, rhs, a, b) in [
            (&selected, &literal, &native_read, &zero),
            (&literal, &selected, &zero, &native_read),
        ] {
            let components = finite_sequence_equalities(lhs, rhs).unwrap();
            assert_eq!(components.len(), 1);
            let expected =
                program_value_comparison_proposition(a, ComparisonOperator::Equal, b).unwrap();
            assert_eq!(components[0], expected);
        }
        let member: StoredProgramValue = ExecutionValue::Shared(root.clone()).into();
        let membership = sequence_membership_disjunction(&member, &literal);
        assert_eq!(
            membership,
            finite_sequence_equalities(&selected, &literal).unwrap()[0]
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!root.has_cached_native_argument());
    }
}

#[test]
fn wide_sequence_membership_compares_admitted_calls_at_their_declared_width() {
    use crate::kernel::{KernelMemoryRead, KernelTermExport, MachineIntegerType as T};
    let _session = VerificationSession::enter();
    let state = ExecutionState::new();
    let point = state.program_point().for_exact_read();
    let address = Address::symbolic(Variable(1_031_860));
    for format in [T::Int128, T::UInt128] {
        let ty = format.program_type();
        let read = KernelMemoryRead::at(point.clone(), &address)
            .scalar_operand(format, LoadKind::of_type(ty).unwrap());
        let member: StoredProgramValue = ExecutionValue::Shared(read.clone()).into();
        let literal = roots::machine_value(format, roots::machine_literal(format, 27));
        let sequence = |values| SequenceTerm::fixture(Some(ty), SequenceTermNode::Literal(values));
        let native_read = roots::machine_value(
            format,
            roots::read_root(
                format,
                point.clone(),
                address.clone(),
                LoadKind::of_type(ty).unwrap(),
            ),
        );
        let expected =
            program_value_comparison_proposition(&native_read, ComparisonOperator::Equal, &literal)
                .unwrap();
        let call =
            KernelTerm::fixture_call(KernelType::Program(ty), "wide_member".into(), Vec::new());
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            sequence_membership_disjunction(
                &member,
                &sequence(SequenceValues::from(vec![literal]))
            ),
            expected
        );
        let calls = sequence(SequenceValues::from_values([ExecutionValue::Shared(
            call.clone(),
        )]));
        let comparison = sequence_member_comparisons(&member, &calls).next();
        if format == T::UInt128 {
            let (op, [left, right], truth) =
                comparison.unwrap().written_integer_comparison().unwrap();
            assert!(truth);
            assert_eq!(op, crate::kernel::IntegerComparisonOperator::Equal);
            for (operand, root) in [(left, &read), (right, &call)] {
                let crate::kernel::IntegerNode::Machine(word) = operand.node() else {
                    panic!("expected a full-width observation");
                };
                assert_eq!(word.ty(), format);
                assert_eq!(word.producer().id(), root.id());
            }
        } else {
            assert!(comparison.is_none());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!read.has_cached_native_argument());
        assert!(!call.has_cached_native_argument());
    }
}

#[test]
fn refinement_sequence_slots_preserve_numeric_projection_and_left_carrier_refusal() {
    use crate::kernel::{Pointer, PointerIntegerKind, PointerIntegerValue};
    let _session = VerificationSession::enter();
    let ty = ProgramType::UInt64;
    let numeric = ProgramValue::uint64_literal(9);
    let tagged = ProgramValue::PointerInteger(PointerIntegerValue {
        numeric: Box::new(numeric.clone()),
        pointer: Box::new(Pointer::new(
            Address::symbolic(Variable(1_031_849)),
            ProgramType::Int32.ptr(),
        )),
        kind: PointerIntegerKind::Tagged,
    });
    let sequence = |values| SequenceTerm::fixture(Some(ty), SequenceTermNode::Literal(values));
    let lhs = sequence(SequenceValues::from(vec![numeric.clone()]));
    let expected =
        program_value_comparison_proposition(&numeric, ComparisonOperator::Equal, &tagged).unwrap();
    for values in [
        SequenceValues::from(vec![tagged.clone()]),
        SequenceValues::from_values([ExecutionValue::Native(tagged)]),
    ] {
        let rhs = sequence(values);
        assert_eq!(
            finite_sequence_equalities(&lhs, &rhs),
            Some(vec![expected.clone()])
        );
        assert_eq!(
            paired_sequence_integer_equalities(&lhs, &rhs).collect::<Vec<_>>(),
            vec![expected.clone()]
        );
        assert!(finite_sequence_equalities(&rhs, &lhs).is_none());
        assert!(
            paired_sequence_integer_equalities(&rhs, &lhs)
                .next()
                .is_none()
        );
    }
    let longer = sequence(SequenceValues::from(vec![numeric.clone(), numeric]));
    assert_eq!(paired_sequence_integer_equalities(&lhs, &longer).count(), 1);
}

#[test]
fn float_sequence_membership_preserves_read_points_and_exact_identity() {
    let _session = VerificationSession::enter();
    let address = Address::symbolic(Variable(1_031_861));
    for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
        let ty = format.program_type();
        let word = |n| match format {
            KernelFloatType::Float32 => {
                format.written_literal(MachineIntegerType::UInt32, u128::from(n))
            }
            KernelFloatType::Float64 => format.literal_from_bits(n),
        };
        let (sign, nan) = match format {
            KernelFloatType::Float32 => (1 << 31, u64::from(f32::NAN.to_bits())),
            KernelFloatType::Float64 => (1 << 63, f64::NAN.to_bits()),
        };
        let value = |n| format.retain(word(n));
        let zero = value(0);
        let memory = SymbolicMemory::new();
        let selected = std::array::from_fn::<_, 2, _>(|_| {
            let point = ProgramPoint::starting_at(&memory).for_exact_read();
            KernelTerm::float_read(format, point, address.shared().clone())
        });
        assert_ne!(selected[0], selected[1]);
        let compare = |element: ExecutionValue, values| {
            let sequence = SequenceTerm::fixture(Some(ty), SequenceTermNode::Literal(values));
            sequence_membership_disjunction(&element.into(), &sequence)
        };
        let exports = KernelTermExport::float_export_count();
        for (left, right) in [(&selected[0], &selected[1]), (&selected[1], &selected[0])] {
            let claim = compare(
                ExecutionValue::Shared(left.clone()),
                SequenceValues::from_values([ExecutionValue::Shared(right.clone())]),
            );
            let Proposition::ConditionIs(condition, true) = claim else {
                panic!("expected a float equality")
            };
            let [a, b] = condition.producer_view().float_identity_operands().unwrap();
            assert_eq!(a.format(), format);
            assert_eq!(b.format(), format);
            assert_eq!(a.retained_operand(), *left);
            assert_eq!(b.retained_operand(), *right);
        }
        for (left, right, equal) in [
            (value(sign), zero.clone(), false),
            (value(nan), value(nan), true),
        ] {
            let root = FloatOperandView::from_value(&left)
                .unwrap()
                .retained_operand();
            for claim in [
                compare(
                    ExecutionValue::Shared(root.clone()),
                    SequenceValues::from(vec![right.clone()]),
                ),
                compare(
                    ExecutionValue::Native(right),
                    SequenceValues::from_values([ExecutionValue::Shared(root)]),
                ),
            ] {
                let Proposition::ConditionIs(condition, true) = claim else {
                    panic!("expected a float equality")
                };
                assert_eq!(
                    condition.producer_view().closed_float_predicate_value(),
                    Some(equal)
                );
            }
        }
        assert_eq!(KernelTermExport::float_export_count(), exports);
        assert!(
            selected
                .iter()
                .all(|root| !root.has_cached_native_argument())
        );
    }
}

#[test]
fn algebraic_membership_borrows_the_selected_calls_and_refuses_an_integer_slot() {
    let _session = VerificationSession::enter();
    let ty = crate::kernel::KernelMatch::test_scrutinee(vec![]).algebraic_type;
    let cell = Address::symbolic(Variable(10_993_437));
    let state = ExecutionState::new();
    let read = StoredMachineTerm::read_at(&state, &cell, MachineIntegerType::Int32);
    let word = read.root().unwrap().clone();
    let left =
        KernelTerm::algebraic_call(ty.clone(), "left_member".into(), vec![(word.clone(), None)]);
    let right = KernelTerm::algebraic_call(ty, "right_member".into(), vec![(word.clone(), None)]);
    let element = StoredProgramValue::from(ExecutionValue::Shared(left.clone()));
    let sequence = SequenceTerm::fixture(
        Some(element.program_type()),
        SequenceTermNode::Literal(SequenceValues::from_values([
            ExecutionValue::Native(int32(0)),
            ExecutionValue::Shared(right.clone()),
        ])),
    );
    let exports = crate::kernel::KernelTermExport::machine_export_count();
    let mut comparisons = sequence_member_comparisons(&element, &sequence);
    let Some(Proposition::Equal(Term::Algebraic(member), Term::Algebraic(candidate))) =
        comparisons.next()
    else {
        panic!("an algebraic equality");
    };
    let condition = crate::kernel::StoredConditionTerm::algebraic_equation(&member, &candidate);
    assert_eq!(
        condition.operand_view().algebraic_equality(),
        Some([left.clone(), right.clone()])
    );
    assert!(comparisons.next().is_none());
    assert_eq!(
        crate::kernel::KernelTermExport::machine_export_count(),
        exports
    );
    assert!(!left.has_cached_native_argument());
    assert!(!right.has_cached_native_argument());
    assert!(!word.has_cached_machine_leaf());

    // Request written output after checking the retained path's cold caches.
    let written = StoredProgramValue::from(ExecutionValue::Shared(right));
    let expected = program_value_comparison_proposition(
        element.old_form(),
        ComparisonOperator::Equal,
        written.old_form(),
    )
    .expect("written algebraic equality");
    let Proposition::Equal(Term::Algebraic(expected_member), Term::Algebraic(expected_candidate)) =
        expected
    else {
        panic!("written algebraic equality");
    };
    let expected = crate::kernel::StoredConditionTerm::algebraic_equation(
        &expected_member,
        &expected_candidate,
    );
    assert!(
        condition
            .operand_view()
            .syntax_equal(expected.operand_view())
    );
}

#[test]
fn wide_pointer_membership_keeps_both_counts_cold() {
    let _session = VerificationSession::enter();
    let base = Address::symbolic(Variable(10_993_438));
    let thin = ProgramValue::typed_pointer(base, ProgramType::UInt8.ptr());
    let ProgramValue::Pointer(thin) = thin else {
        panic!("thin pointer");
    };
    let format = MachineIntegerType::UInt64;
    let guard = KernelTerm::variable(KernelType::Bool, Variable(10_993_439));
    let count = |bits| {
        KernelTerm::machine_if_shared(
            format,
            [
                guard.clone(),
                KernelTerm::written_machine_literal(format, bits),
                KernelTerm::written_machine_literal(format, 0),
            ],
        )
    };
    let counts = [count(1), count(2)];
    let pointers = counts
        .each_ref()
        .map(|count| thin.shared().with_element_count(count.clone()));
    let [left, right] = pointers
        .clone()
        .map(|pointer| ExecutionValue::Shared(KernelTerm::shared_pointer_value(pointer)));
    let element = StoredProgramValue::from(left);
    let sequence = SequenceTerm::fixture(
        Some(element.program_type()),
        SequenceTermNode::Literal(SequenceValues::from_values([right])),
    );
    let exports = crate::kernel::KernelTermExport::machine_export_count();
    let mut comparisons = sequence_member_comparisons(&element, &sequence);
    let Some(Proposition::ConditionIs(condition, true)) = comparisons.next() else {
        panic!("complete pointer equality");
    };
    let Some(crate::kernel::PointerEquality::Pointer([left, right])) = condition.pointer_equality()
    else {
        panic!("complete pointer operands");
    };
    for ((pointer, expected), count) in [left, right].into_iter().zip(&pointers).zip(&counts) {
        assert!(pointer.same_source_payload(expected));
        assert_eq!(pointer.len(), Some(count));
        assert!(!count.has_cached_machine_leaf());
    }
    assert!(comparisons.next().is_none());
    assert_eq!(
        crate::kernel::KernelTermExport::machine_export_count(),
        exports
    );
}

#[test]
fn sequence_domains_resolve_at_a_use_and_reject_mixed_values_before_reduction() {
    let _session = crate::kernel::VerificationSession::enter();
    let signed = crate::kernel::SequenceType::of(ProgramType::Int32).unwrap();
    let unsigned = crate::kernel::SequenceType::of(ProgramType::UInt32).unwrap();
    let empty = SequenceTerm::literal([]).unwrap();
    assert_eq!(empty.ty(), crate::kernel::SequenceType::EMPTY);
    assert!(crate::kernel::SequenceType::of(ProgramType::Void).is_none());
    assert!(crate::kernel::SequenceType::of(ProgramType::Int32.array(2)).is_none());
    let left = ExecutionValue::Shared(KernelTerm::int32_literal(0));
    let right = ExecutionValue::Shared(
        KernelTerm::int32_literal(1).with_machine_observation_type(MachineIntegerType::UInt32),
    );
    assert!(SequenceTerm::literal([left.clone(), right.clone()]).is_none());
    let words = SequenceTerm::literal([left]).unwrap();
    let combined = SequenceTerm::concatenate(empty.clone(), words.clone(), false).unwrap();
    assert_eq!(combined.ty(), signed);
    assert_eq!(
        Term::Sequence(combined).value_type(),
        Some(KernelType::Sequence(signed))
    );
    assert_eq!(empty.ty(), crate::kernel::SequenceType::EMPTY);
    assert!(
        SequenceTerm::concatenate(SequenceTerm::empty_at(unsigned), words.clone(), false).is_none()
    );
    assert!(
        SequenceTerm::concatenate(
            words.clone(),
            SequenceTerm::literal([right.clone()]).unwrap(),
            true
        )
        .is_none()
    );
    assert!(words.map_program_values(|_| right.clone()).is_none());
}
