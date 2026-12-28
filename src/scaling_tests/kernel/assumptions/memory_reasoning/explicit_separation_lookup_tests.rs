// Scaling tests of `src/kernel/assumptions/memory_reasoning.rs` (module `explicit_separation_lookup_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

/// Whether two ranges are disjoint by a stated separation reads only the
/// separations filed under the blocks related to the queried bases. A wide
/// queried range and a base reached through a proven equality once scanned
/// every separation, so unrelated separations made each query linear in
/// their number.
#[test]
fn explicit_separation_lookup_reads_only_related_blocks() {
    let pointer = |id| Address::symbolic(Variable(id));
    let narrow = |base: Address| crate::kernel::test_terms::int32_width_range(base, 0, 8, 1);
    let wide = |base: Address| {
        crate::kernel::test_terms::wide_range(
            base,
            crate::kernel::test_terms::int32_literal(0),
            crate::kernel::test_terms::int32_literal(8),
            1,
        )
    };
    let separation = |left: MemoryRange, right: MemoryRange| Proposition::ResourceSeparate {
        left: Box::new(Resource::Memory(left)),
        right: Box::new(Resource::Memory(right)),
    };
    let mut works = Vec::new();
    for size in [16u64, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let model = pointer(9_887_001);
        let alias = pointer(9_887_002);
        let node = pointer(9_887_003);
        let mut context = PureFactContext::new();
        for index in 0..size {
            context = context.assume_proposition(separation(
                narrow(pointer(9_888_000 + 2 * index)),
                narrow(pointer(9_888_001 + 2 * index)),
            ));
        }
        context =
            context.assume_proposition(separation(narrow(model.clone()), narrow(node.clone())));
        context = context.assume_condition_field(
            StoredConditionTerm::address_equal(&alias.clone(), &model),
            true,
        );
        let (separate, separate_work) = crate::instrumentation::measure_deterministic_work(|| {
            context.memory_ranges_proven_disjoint_by_explicit_separation_for_memory_resolution(
                &narrow(alias.clone()),
                &narrow(node.clone()),
            )
        });
        assert!(
            separate,
            "the separation reaches the alias through its base equality"
        );
        let (unrelated, unrelated_work) =
            crate::instrumentation::measure_deterministic_work(|| {
                context.memory_ranges_proven_disjoint_by_explicit_separation_for_memory_resolution(
                    &wide(pointer(9_887_004)),
                    &narrow(pointer(9_887_005)),
                )
            });
        assert!(!unrelated, "no separation covers unrelated ranges");
        works.push((size, separate_work, unrelated_work));
    }
    let (_, first_separate, first_unrelated) = works[0];
    for &(size, separate, unrelated) in &works[1..] {
        assert!(
            separate <= first_separate + 16 && unrelated <= first_unrelated + 16,
            "the lookup grows with unrelated separations at {size}: {works:?}"
        );
    }
}

/// Wide facts used to share one global bucket. Both queried bases are
/// aliases admitted after the separation, so selecting their literal blocks
/// alone would lose the witness while filtering the unrelated wide facts.
#[test]
fn wide_separation_lookup_ignores_unrelated_wide_facts() {
    let pointer = |id| Address::symbolic(Variable(id));
    let narrow = |base| crate::kernel::test_terms::int32_literal_range(base, 0, 4);
    let wide = |base| {
        crate::kernel::test_terms::wide_range(
            base,
            crate::kernel::test_terms::uint64_literal(0),
            crate::kernel::test_terms::uint64_literal(8),
            4,
        )
    };
    let separation = |left, right| Proposition::ResourceSeparate {
        left: Box::new(Resource::Memory(left)),
        right: Box::new(Resource::Memory(right)),
    };
    let mut samples = Vec::new();
    for size in [8u64, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let (left, right) = (pointer(9_990_000), pointer(9_990_001));
        let (left_alias, right_alias) = (pointer(9_990_002), pointer(9_990_003));
        let mut context = PureFactContext::new();
        for index in 0..size {
            context = context.assume_proposition(separation(
                wide(pointer(9_991_000 + index * 2)),
                wide(pointer(9_991_001 + index * 2)),
            ));
        }
        context = context
            .assume_proposition(separation(wide(left.clone()), wide(right.clone())))
            .assume_condition_field(
                StoredConditionTerm::address_equal(&left_alias.clone(), &left),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::address_equal(&right_alias.clone(), &right),
                true,
            );
        let (answers, work) = crate::instrumentation::measure_deterministic_work(|| {
            (
                context.memory_ranges_proven_disjoint_by_explicit_separation_for_memory_resolution(
                    &narrow(left_alias.clone()),
                    &narrow(right_alias.clone()),
                ),
                context.range_proven_disjoint_from_access(
                    &narrow(left_alias.clone()),
                    &right_alias,
                    4,
                ),
                context.ranges_directly_disjoint_from_access(
                    &[narrow(left_alias.clone())],
                    &right_alias,
                    4,
                ),
                context.memory_ranges_proven_disjoint_by_explicit_separation_for_memory_resolution(
                    &wide(pointer(9_990_004)),
                    &wide(pointer(9_990_005)),
                ),
            )
        });
        assert_eq!(answers, (true, true, true, false));
        samples.push(work);
    }
    eprintln!("wide separation query work: {samples:?}");
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 16),
        "wide separation lookup scans unrelated facts: {samples:?}"
    );
}

#[test]
fn wide_separation_lookup_scales_with_its_related_alias_chain() {
    let pointer = |id| Address::symbolic(Variable(9_992_000 + id));
    let wide = |base| {
        crate::kernel::test_terms::wide_range(
            base,
            crate::kernel::test_terms::uint64_literal(0),
            crate::kernel::test_terms::uint64_literal(8),
            4,
        )
    };
    let mut samples = Vec::new();
    for size in [4u64, 16, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let witness = Proposition::ResourceSeparate {
            left: Box::new(Resource::Memory(wide(pointer(0)))),
            right: Box::new(Resource::Memory(wide(pointer(1)))),
        };
        let mut context = PureFactContext::new().assume_proposition(witness);
        for index in 1..=size {
            for side in [0, 1] {
                context = context.assume_condition_field(
                    StoredConditionTerm::address_equal(
                        &pointer(2 * index + side),
                        &pointer(2 * (index - 1) + side),
                    ),
                    true,
                );
            }
        }
        let left = crate::kernel::test_terms::int32_literal_range(
            pointer(2 * size).offset_by_bytes(4),
            0,
            2,
        );
        let right = crate::kernel::test_terms::int32_literal_range(
            pointer(2 * size + 1).offset_by_bytes(8),
            0,
            2,
        );
        let (proved, work) = crate::instrumentation::measure_deterministic_work(|| {
            context.memory_ranges_proven_disjoint_by_explicit_separation_for_memory_resolution(
                &left, &right,
            )
        });
        assert!(
            proved,
            "translated windows retain their aliased wide witness"
        );
        samples.push(work);
    }
    eprintln!("wide separation alias-chain work: {samples:?}");
    assert!(
        samples.windows(2).all(|pair| pair[1] <= 5 * pair[0] + 32),
        "wide separation query is superlinear in its aliases: {samples:?}"
    );
}

/// Several separations with one common side should traverse that side's
/// containment graph once. Its last edge points back to the root. Extending
/// the cycle with the missing edge must make the same query succeed.
#[test]
fn repeated_separation_sides_share_a_cyclic_containment_walk() {
    let mut samples = Vec::new();
    for size in [4u64, 16, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let range = |id, end| {
            Resource::Memory(crate::kernel::test_terms::int32_width_range(
                Address::symbolic(Variable(id)),
                0,
                end,
                1,
            ))
        };
        let owner = |i| range(8_010_000 + i, 1);
        let contains = |parent, child| Proposition::ResourceContains {
            parent: Box::new(parent),
            child: Box::new(child),
        };
        let mut context = PureFactContext::new();
        for i in 0..size {
            context = context
                .assume_proposition(contains(owner(i), owner((i + 1) % size)))
                .assume_proposition(Proposition::ResourceSeparate {
                    left: Box::new(owner(0)),
                    right: Box::new(range(8_020_000, i as u32 + 1)),
                });
        }
        let missing = range(8_010_000, 2);
        let other = range(8_020_000, 1);
        let (separate, work) = crate::instrumentation::measure_deterministic_work(|| {
            context.proves_resource_separate(&missing, &other)
        });
        assert!(!separate);
        let extended = context.assume_proposition(contains(owner(size - 1), missing.clone()));
        assert!(extended.proves_resource_separate(&missing, &other));
        samples.push((size, work));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= 5 * pair[0].1 + 32,
            "repeated containment: {samples:?}"
        );
    }
}

/// What a resource folded again is separate from follows from the facts about
/// what it was. Neither the check nor the choice of premises reads what else
/// those facts say it is separate from.
#[test]
fn a_refolded_resource_reads_only_the_separation_asked_for() {
    let named = |name: &str| Resource::Composite {
        name: name.to_string(),
        arguments: Vec::<crate::kernel::AlgebraicValue>::new().into(),
    };
    let cell = |index| {
        Resource::Memory(crate::kernel::test_terms::int32_width_range(
            Address::symbolic(Variable(9_889_000 + index)),
            0,
            1,
            4,
        ))
    };
    let separate = |left: &Resource, right: &Resource| Proposition::ResourceSeparate {
        left: Box::new(left.clone()),
        right: Box::new(right.clone()),
    };
    let contains = |parent: &Resource, child: &Resource| Proposition::ResourceContains {
        parent: Box::new(parent.clone()),
        child: Box::new(child.clone()),
    };
    let works = [16u64, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let (first, second, last) = (named("first"), named("second"), named("last"));
        let mut context = PureFactContext::new()
            .assume_proposition(contains(&first, &second))
            .assume_proposition(contains(&second, &last));
        for index in 0..size {
            context = context.assume_proposition(separate(&first, &cell(index)));
        }
        let goal = separate(&last, &cell(size / 2));
        let (proved, checking) = crate::instrumentation::measure_deterministic_work(|| {
            context.proves_resource_separate(&last, &cell(size / 2))
        });
        assert!(proved);
        let (selected, choosing) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::search::ProofSearch::atomic_derivation_premises(
                &context, &goal, true, false,
            )
        });
        let (premises, _, _) = selected.expect("the stated separation proves it");
        assert!(premises.contains_assumed_exact(&separate(&first, &cell(size / 2))));
        assert!(!premises.contains_assumed_exact(&separate(&first, &cell(0))));
        assert!(!context.proves_resource_separate(&last, &cell(size)));
        (checking, choosing)
    });
    assert!(
        works.iter().all(
            |(checking, choosing)| *checking <= works[0].0 + 16 && *choosing <= works[0].1 + 64
        ),
        "{works:?}"
    );
}
