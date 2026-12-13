// Matching two resources' retained fields compares each pair of roots once.
// The work is linear in the field count and does not grow with unrelated
// facts in the context.

fn field_root_matching_work(fields: u64, unrelated: u64) -> usize {
    use crate::kernel::{CompareRelation, ResourceFieldValues, StoredConditionTerm};
    let _session = crate::kernel::VerificationSession::enter();
    let word = |id: u64| OldMachineTerm::var(Variable(id));
    let value = |id: u64| AlgebraicValue::Program(crate::kernel::uint32(word(id)));
    let equal = |left: u64, right: u64| {
        Proposition::condition_is(
            StoredConditionTerm::machine_compare(
                MachineIntegerType::UInt32,
                CompareRelation::Equal,
                [
                    crate::kernel::MachineOperandView::Old(&word(left)),
                    crate::kernel::MachineOperandView::Old(&word(right)),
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
        (0..depth).fold(OldMachineTerm::var(Variable(base)), |term, _| {
            OldMachineTerm::logical_machine_binary(
                MachineIntegerType::UInt32,
                MachineBinaryOp::Add,
                term,
                OldMachineTerm::uint32_constant(1),
            )
        })
    };
    let (left_word, right_word) = (chain(990_500_001), chain(990_500_002));
    let field = |word: OldMachineTerm| {
        ResourceFieldValues::from_minted(vec![AlgebraicValue::Program(crate::kernel::uint32(word))])
    };
    let (left, right) = (field(left_word.clone()), field(right_word.clone()));
    let context = PureFactContext::new().assume_proposition(Proposition::condition_is(
        StoredConditionTerm::machine_compare(
            MachineIntegerType::UInt32,
            CompareRelation::Equal,
            [
                crate::kernel::MachineOperandView::Old(&left_word),
                crate::kernel::MachineOperandView::Old(&right_word),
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
