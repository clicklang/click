use crate::kernel::test_terms as field_terms;
// Matching two resources' retained fields compares each pair of roots once.
// The work is linear in the field count and does not grow with unrelated
// facts in the context.

fn field_root_matching_work(fields: u64, unrelated: u64) -> usize {
    use crate::kernel::{CompareRelation, ResourceFieldValues, StoredConditionTerm};
    let _session = crate::kernel::VerificationSession::enter();
    let word = |id: u64| field_terms::uint32_var(Variable(id));
    let value = |id: u64| AlgebraicValue::Program(field_terms::uint32_value(word(id)));
    let equal = |left: u64, right: u64| {
        Proposition::condition_is(
            StoredConditionTerm::machine_compare(
                MachineIntegerType::UInt32,
                CompareRelation::Equal,
                [
                    field_terms::view(&word(left)),
                    field_terms::view(&word(right)),
                ],
            ),
            true,
        )
    };
    let left =
        ResourceFieldValues::from_minted((0..fields).map(|i| value(990_100_000 + i)).collect());
    let right =
        ResourceFieldValues::from_minted((0..fields).map(|i| value(990_200_000 + i)).collect());
    let mut context = PureFactContext::new();
    for index in 0..fields {
        context = context.assume_proposition(equal(990_100_000 + index, 990_200_000 + index));
    }
    for index in 0..unrelated {
        context = context.assume_proposition(equal(990_300_000 + index, 990_400_000 + index));
    }
    let (matched, work) = crate::instrumentation::measure_deterministic_work(|| {
        left.roots()
            .zip(right.roots())
            .all(|(left, right)| resource_field_roots_proven_equal(left, right, &context))
    });
    assert!(matched, "{fields} fields proven equal field by field");
    work
}

#[test]
fn field_root_matching_does_not_grow_with_unrelated_facts() {
    let baseline = field_root_matching_work(4, 0);
    for unrelated in [16, 64, 256] {
        assert_eq!(
            field_root_matching_work(4, unrelated),
            baseline,
            "{unrelated} unrelated facts"
        );
    }
}

#[test]
fn field_root_matching_is_linear_in_the_field_count() {
    let one = field_root_matching_work(1, 0);
    for fields in [4, 16, 64] {
        let work = field_root_matching_work(fields, 0);
        assert!(
            work <= fields as usize * one,
            "{fields} fields took {work}, one took {one}"
        );
    }
}

// A pair whose values are deep expressions: reading the two fields as
// roots (identity, numeric word, operand view) adds work that does not grow
// with depth to the equality decision itself.
//
// The decision `machine_values_equal_for_memory_resolution` is measured on
// its own. A stated equality joins the two words' classes, so the decision
// reads those classes and does not grow with depth either.
fn deep_field_root_matching_work(depth: usize, decision_only: bool) -> usize {
    use crate::kernel::{
        CompareRelation, ResourceFieldRoot, ResourceFieldValues, StoredConditionTerm,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let chain = |base: u64| {
        (0..depth).fold(field_terms::uint32_var(Variable(base)), |term, _| {
            field_terms::binary(
                MachineIntegerType::UInt32,
                MachineBinaryOp::Add,
                term,
                field_terms::uint32_literal(1),
            )
        })
    };
    let (left_word, right_word) = (chain(990_500_001), chain(990_500_002));
    let field = |word| {
        ResourceFieldValues::from_minted(vec![AlgebraicValue::Program(field_terms::uint32_value(
            word,
        ))])
    };
    let (left, right) = (field(left_word.clone()), field(right_word.clone()));
    let context = PureFactContext::new().assume_proposition(Proposition::condition_is(
        StoredConditionTerm::machine_compare(
            MachineIntegerType::UInt32,
            CompareRelation::Equal,
            [
                field_terms::view(&left_word),
                field_terms::view(&right_word),
            ],
        ),
        true,
    ));
    if !decision_only {
        let (matched, work) = crate::instrumentation::measure_deterministic_work(|| {
            resource_field_roots_proven_equal(
                left.root(0).unwrap(),
                right.root(0).unwrap(),
                &context,
            )
        });
        assert!(matched, "depth {depth} proven equal by the context");
        return work;
    }
    let (Some(ResourceFieldRoot::Program(left)), Some(ResourceFieldRoot::Program(right))) =
        (left.root(0), right.root(0))
    else {
        unreachable!("program fields")
    };
    let (left, right) = (left.numeric_value(), right.numeric_value());
    let (Some((format, left)), Some((_, right))) = (
        left.value().written_machine(),
        right.value().written_machine(),
    ) else {
        unreachable!("machine words")
    };
    let (equal, work) = crate::instrumentation::measure_deterministic_work(|| {
        crate::kernel::reasoning::machine_values_equal_for_memory_resolution(
            format, left, right, &context,
        )
    });
    assert!(equal, "depth {depth} decided equal");
    work
}

#[test]
fn field_root_matching_adds_no_work_that_grows_with_field_depth() {
    // Building and deciding the deep words recurses on their depth.
    std::thread::Builder::new()
        .name("field-root-matching-depth".into())
        .stack_size(64 * 1024 * 1024)
        .spawn(|| {
            let overhead = |depth| {
                deep_field_root_matching_work(depth, false)
                    - deep_field_root_matching_work(depth, true)
            };
            let baseline = overhead(2);
            let decision = deep_field_root_matching_work(2, true);
            for depth in [8, 32, 64] {
                assert_eq!(overhead(depth), baseline, "depth {depth}");
                assert_eq!(
                    deep_field_root_matching_work(depth, true),
                    decision,
                    "decision at depth {depth}"
                );
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

// A folded resource may still be indexed by the value read before a call.
// It matches a read after the call only when the whole slot survived.
// The stored read is the only link needed back through earlier history.
fn algebraic_slot_work(history: usize) -> usize {
    use crate::kernel::{
        TypeApplication, TypeParameterName, ValueLayout, ValueLayouts, VerificationSession,
    };
    let _session = VerificationSession::enter();
    let parameter = TypeParameterName::of(&AlgebraicType::primitive(TypeApplication::new(
        "slot_tests::Slot".into(),
        vec![],
    )));
    let ty = parameter.algebraic_type();
    let layout = ValueLayout {
        size: 8,
        alignment: 8,
    };
    let _layouts = ValueLayouts::new([(ty.clone(), layout)]).unwrap().enter();
    let width = ProgramType::Parameter(parameter).byte_width();
    let cell = Address::new("slot".into(), AddressOffset::constant(0));
    let facts = PureFactContext::new();
    let point = ProgramPoint::starting_at;
    let base = SymbolicMemory::new().with_block("slot", width + 1);
    let old = point(&base);
    let mut base = base.store(
        cell.clone(),
        AlgebraicTermNode::parameter_load_at(old.clone(), cell.clone(), parameter),
    );
    for index in 0..history {
        base = base.store(
            cell.offset_by_bytes(width),
            ProgramValue::UInt8(crate::kernel::RetainedUInt8::literal(index as u128)),
        );
    }
    let havoc = |offset| {
        point(&base.clone().with_call_memory_havoc(
            Variable(990_600_001),
            &[field_terms::int32_literal_range(
                cell.offset_by_bytes(offset),
                0,
                1,
            )],
            &facts,
            None,
        ))
    };
    let adjacent = havoc(width);
    let overlap = havoc(width - 1);
    let (matched, work) = crate::instrumentation::measure_deterministic_work(|| {
        same_algebraic_cell(&old, &adjacent, &cell, &ty, &facts)
    });
    assert!(matched);
    assert!(!same_algebraic_cell(&old, &overlap, &cell, &ty, &facts));
    // A snapshot of those same contents, without the producing call on
    // its path, cannot substitute a different invocation's history.
    let detached = ProgramPoint::detached(&adjacent.seen_memory());
    assert!(!same_algebraic_cell(&old, &detached, &cell, &ty, &facts));
    work
}

#[test]
fn matching_an_algebraic_slot_across_a_call_uses_only_its_recorded_source() {
    let baseline = algebraic_slot_work(0);
    for history in [16, 64, 256] {
        assert_eq!(algebraic_slot_work(history), baseline);
    }
}
