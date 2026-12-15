use crate::kernel::test_terms as roots;
// Deterministic scaling tests for condition matching in memory resolution.

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn exact_memory_condition_matches_ignore_other_facts() {
    let var = |id| roots::int32_var(Variable(id));
    let condition = |kind, left, right| match kind {
        0 => crate::kernel::IntegerComparisonOperator::Equal.written(
            crate::kernel::IntegerTerm::var(Variable(left)).into(),
            crate::kernel::IntegerTerm::var(Variable(right)).into(),
        ),
        1 => StoredConditionTerm::address_equal(
            &Address::symbolic(Variable(left)),
            &Address::symbolic(Variable(right)),
        ),
        2 => roots::root_condition::uint64_less_than(
            roots::uint64_var(Variable(left)),
            roots::uint64_var(Variable(right)),
        ),
        3 => roots::root_condition::signed_less_than(
            roots::folded_add(var(left), roots::int32_literal(1)),
            var(right),
        ),
        _ => unreachable!(),
    };
    for kind in 0..4 {
        for related in [false, true] {
            let mut samples = Vec::new();
            for size in [8u64, 32, 128] {
                let _session = crate::kernel::VerificationSession::enter();
                let mut context = PureFactContext::new();
                for index in 0..size {
                    let left = if related { 950_000 } else { index };
                    context =
                        context.assume_condition_field(condition(kind, left, index + 10_000), true);
                }
                let goal = condition(kind, 950_000, 950_001);
                let (found, missing_work) =
                    crate::instrumentation::measure_deterministic_work(|| {
                        context
                            .has_matching_stored_condition_fact_for_memory_resolution(&goal, true)
                    });
                assert!(!found, "unmatched conditions need an explicit fact");
                context = context.assume_condition_field(goal.clone(), true);
                let (found, hit_work) = crate::instrumentation::measure_deterministic_work(|| {
                    context.has_matching_stored_condition_fact_for_memory_resolution(&goal, true)
                });
                assert!(found);
                samples.push((missing_work, hit_work));
            }
            eprintln!("exact condition kind={kind}, related={related}: {samples:?}");
            assert!(
                samples.iter().all(|sample| *sample == samples[0]),
                "condition matching scans facts: kind={kind}, related={related}, {samples:?}"
            );
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn symmetric_memory_condition_matches_ignore_other_facts() {
    use CompareRelation::*;
    use MachineIntegerType::*;
    for format in [Int32, UInt32] {
        for relation in [Equal, LessThan] {
            for related in [false, true] {
                let mut samples = Vec::new();
                for size in [8u64, 16, 32] {
                    let _session = crate::kernel::VerificationSession::enter();
                    let term = |id| {
                        roots::folded_add(roots::int32_var(Variable(id)), roots::int32_literal(1))
                    };
                    let condition = |left, right, relation| {
                        crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                            format,
                            relation,
                            [
                                crate::kernel::MachineOperandView::Shared(&term(left)),
                                crate::kernel::MachineOperandView::Shared(&term(right)),
                            ],
                        )
                    };
                    let mut context = PureFactContext::new();
                    for index in 0..size {
                        context = context.assume_condition_field(
                            condition(
                                if related { 970_000 } else { index },
                                index + 10_000,
                                relation,
                            ),
                            true,
                        );
                    }
                    let fact = condition(970_000, 970_001, relation);
                    let reverse = match relation {
                        Equal => Equal,
                        LessThan => GreaterThan,
                        LessEqual => GreaterEqual,
                        GreaterThan => LessThan,
                        GreaterEqual => LessEqual,
                    };
                    let goal = condition(970_001, 970_000, reverse);
                    for value in [false, true] {
                        let context = context.clone().assume_condition_field(fact.clone(), value);
                        let (found, work) =
                            crate::instrumentation::measure_deterministic_work(|| {
                                context.has_matching_stored_condition_fact_for_memory_resolution(
                                    &goal, value,
                                )
                            });
                        assert!(found);
                        samples.push(work);
                    }
                }
                eprintln!("symmetric {format:?} {relation:?} related={related}: {samples:?}");
                assert!(
                    samples
                        .as_chunks::<2>()
                        .0
                        .iter()
                        .all(|pair| pair == &samples[..2]),
                    "{samples:?}"
                );
            }
        }
    }
}

#[test]
fn equivalent_equality_spellings_use_bounded_lookups() {
    use CompareRelation::Equal;
    use MachineIntegerType::{Int32, UInt32};
    for kind in 0..3 {
        let mut samples = Vec::new();
        for size in [8u64, 16, 32] {
            let _session = crate::kernel::VerificationSession::enter();
            let word =
                |id| roots::folded_add(roots::int32_var(Variable(id)), roots::int32_literal(1));
            let comparison = |format, left, right| {
                crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    format,
                    Equal,
                    [
                        crate::kernel::MachineOperandView::Shared(&word(left)),
                        crate::kernel::MachineOperandView::Shared(&word(right)),
                    ],
                )
            };
            let offset = |left, right| {
                StoredConditionTerm::written_offset_equal(
                    &AddressOffset::variable(Variable(left)),
                    &AddressOffset::variable(Variable(right)),
                )
            };
            let mut context = PureFactContext::new();
            for index in 0..size {
                context = context.assume_condition_field(
                    if kind == 2 {
                        offset(index, index + 10_000)
                    } else {
                        comparison(Int32, index, index + 10_000)
                    },
                    true,
                );
            }
            let (fact, goal) = match kind {
                0 => (
                    comparison(Int32, 980_000, 980_001),
                    comparison(UInt32, 980_000, 980_001),
                ),
                1 => (
                    comparison(Int32, 980_000, 980_001),
                    comparison(UInt32, 980_001, 980_000),
                ),
                _ => (offset(980_000, 980_001), offset(980_001, 980_000)),
            };
            for value in [false, true] {
                let held = context.clone().assume_condition_field(fact.clone(), value);
                let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
                    held.has_matching_stored_condition_fact_for_memory_resolution(&goal, value)
                });
                assert!(found);
                samples.push(work);
                assert!(
                    !context.has_matching_stored_condition_fact_for_memory_resolution(&goal, value)
                );
                assert!(
                    !held.has_matching_stored_condition_fact_for_memory_resolution(&goal, !value)
                );
            }
        }
        eprintln!("equivalent equality kind={kind}: {samples:?}");
        assert!(
            samples
                .as_chunks::<2>()
                .0
                .iter()
                .all(|pair| pair == &samples[..2]),
            "{samples:?}"
        );
    }
}

#[test]
fn memory_condition_matching_does_not_walk_alias_classes() {
    for unsigned in [false, true] {
        let compare = |left, right| {
            if unsigned {
                roots::root_condition::unsigned_less_than(left, right)
            } else {
                roots::root_condition::signed_less_than(left, right)
            }
        };
        let mut samples = Vec::new();
        for size in [8u64, 32, 128] {
            let _session = crate::kernel::VerificationSession::enter();
            let left = |id| roots::int32_var(Variable(990_000 + id));
            let right = |id| roots::int32_var(Variable(991_000 + id));
            let mut facts = PureFactContext::new();
            for id in 1..size {
                facts = facts
                    .assume_condition_field(
                        roots::root_condition::int32_equal(left(0), left(id)),
                        true,
                    )
                    .assume_condition_field(
                        roots::root_condition::int32_equal(right(0), right(id)),
                        true,
                    );
            }
            let goal = compare(left(0), right(0));
            let (found, missing) = crate::instrumentation::measure_deterministic_work(|| {
                facts.has_matching_stored_condition_fact_for_memory_resolution(&goal, true)
            });
            assert!(!found);
            let fact = compare(left(size - 1), right(size - 1));
            facts = facts.assume_condition_field(fact, true);
            let (found, hit) = crate::instrumentation::measure_deterministic_work(|| {
                facts.has_matching_stored_condition_fact_for_memory_resolution(&goal, true)
            });
            assert!(found);
            samples.push((missing, hit));
        }
        eprintln!("two memory alias classes unsigned={unsigned} at 8/32/128: {samples:?}");
        for pair in samples.windows(2) {
            assert!(
                pair[1].0 <= pair[0].0 + 32,
                "miss multiplies alias classes: {samples:?}"
            );
            assert!(
                pair[1].1 <= pair[0].1 + 32,
                "hit multiplies alias classes: {samples:?}"
            );
        }
    }
}

#[test]
fn aliased_memory_condition_matches_ignore_unrelated_facts() {
    let var = |id| roots::int32_var(Variable(id));
    let mut samples = Vec::new();
    for size in [8u64, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut facts = PureFactContext::new()
            .assume_condition_field(
                roots::root_condition::int32_equal(var(992_000), var(992_001)),
                true,
            )
            .assume_condition_field(
                roots::root_condition::int32_equal(var(993_000), var(993_001)),
                true,
            );
        for id in 0..size {
            facts = facts.assume_condition_field(
                roots::root_condition::signed_less_than(var(id), var(id + 10_000)),
                true,
            );
        }
        let goal = roots::root_condition::signed_greater_than(var(993_000), var(992_000));
        let source = roots::root_condition::signed_less_than(var(992_001), var(993_001));
        let (found, missing) = crate::instrumentation::measure_deterministic_work(|| {
            facts.has_matching_stored_condition_fact_for_memory_resolution(&goal, true)
        });
        assert!(!found);
        for value in [true, false] {
            let held = facts.clone().assume_condition_field(source.clone(), value);
            let (found, hit) = crate::instrumentation::measure_deterministic_work(|| {
                held.has_matching_stored_condition_fact_for_memory_resolution(&goal, value)
            });
            assert!(found);
            assert!(!held.has_matching_stored_condition_fact_for_memory_resolution(&goal, !value));
            samples.push((missing, hit));
        }
    }
    eprintln!("aliased memory condition beside 8/32/128 unrelated facts: {samples:?}");
    assert!(
        samples.iter().all(|sample| *sample == samples[0]),
        "{samples:?}"
    );
}

#[test]
fn unsigned_memory_condition_matches_ignore_unrelated_facts() {
    let var = |id| roots::int32_var(Variable(id));
    let mut samples = Vec::new();
    for size in [8u64, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut facts = PureFactContext::new()
            .assume_condition_field(
                roots::root_condition::int32_equal(var(994_000), var(994_001)),
                true,
            )
            .assume_condition_field(
                roots::root_condition::int32_equal(var(995_000), var(995_001)),
                true,
            );
        for id in 0..size {
            facts = facts.assume_condition_field(
                roots::root_condition::unsigned_less_than(var(id), var(id + 10_000)),
                true,
            );
        }
        let goal = roots::root_condition::unsigned_greater_than(var(995_000), var(994_000));
        let source = roots::root_condition::unsigned_less_than(var(994_001), var(995_001));
        let (found, missing) = crate::instrumentation::measure_deterministic_work(|| {
            facts.has_matching_stored_condition_fact_for_memory_resolution(&goal, true)
        });
        assert!(!found);
        for value in [true, false] {
            let held = facts.clone().assume_condition_field(source.clone(), value);
            let (found, hit) = crate::instrumentation::measure_deterministic_work(|| {
                held.has_matching_stored_condition_fact_for_memory_resolution(&goal, value)
            });
            assert!(found);
            assert!(!held.has_matching_stored_condition_fact_for_memory_resolution(&goal, !value));
            samples.push((missing, hit));
        }
    }
    eprintln!("unsigned memory conditions beside 8/32/128 facts: {samples:?}");
    assert!(
        samples.iter().all(|sample| *sample == samples[0]),
        "{samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn compound_load_condition_hits_and_misses_ignore_other_facts() {
    for unsigned in [false, true] {
        for related in [false, true] {
            let mut samples = Vec::new();
            for size in [8u64, 32, 128] {
                let _session = crate::kernel::VerificationSession::enter();
                use crate::kernel::test_terms::{
                    int32_add, int32_literal, int32_read, int32_var, int32_variable as var,
                    name_integer_read, root_condition,
                };
                let raw = int32_read(
                    ProgramPoint::at(&crate::kernel::intern_memory(SymbolicMemory::new())),
                    Address::symbolic(Variable(997_000)),
                );
                let named = int32_var(name_integer_read(&raw).0);
                let compound = |term| int32_add(term, int32_literal(1));
                let condition = if unsigned {
                    root_condition::unsigned_less_than
                } else {
                    root_condition::signed_less_than
                };
                let mut facts = PureFactContext::new();
                for id in 0..size {
                    let left = if related {
                        compound(named.clone())
                    } else {
                        var(id)
                    };
                    facts = facts.assume_condition_field(condition(left, var(id + 10_000)), true);
                }
                let source = condition(compound(named), var(998_000));
                let goal = condition(compound(raw), var(998_000));
                assert_ne!(source, goal);
                let (found, miss_work) = crate::instrumentation::measure_deterministic_work(|| {
                    facts.has_matching_stored_condition_fact_for_memory_resolution(&goal, true)
                });
                assert!(!found);
                for value in [false, true] {
                    let held = facts.clone().assume_condition_field(source.clone(), value);
                    let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
                        held.has_matching_stored_condition_fact_for_memory_resolution(&goal, value)
                    });
                    assert!(found);
                    samples.push((miss_work, work));
                }
            }
            eprintln!("compound load unsigned={unsigned}, related={related}: {samples:?}");
            assert!(
                samples
                    .as_chunks::<2>()
                    .0
                    .iter()
                    .all(|pair| pair == &samples[..2]),
                "{samples:?}"
            );
        }
    }
}

#[test]
fn ordinary_condition_misses_do_not_walk_aliases_or_variable_buckets() {
    for aliases in [false, true] {
        let mut samples = Vec::new();
        for size in [8u64, 32, 128] {
            let _session = crate::kernel::VerificationSession::enter();
            let var = |id| roots::int32_var(Variable(930_000 + id));
            let mut context = PureFactContext::new();
            for id in 1..=size {
                let condition = if aliases {
                    roots::root_condition::int32_equal(var(0), var(id))
                } else {
                    roots::root_condition::signed_less_than(var(0), var(id))
                };
                context = context.assume_condition_field(condition, true);
            }
            let goal = roots::root_condition::signed_less_than(var(0), var(1000));
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..4 {
                    assert!(!context.has_condition_fact(goal.clone(), true));
                }
            });
            samples.push(work);
        }
        eprintln!("ordinary condition aliases={aliases}: {samples:?}");
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 32),
            "{samples:?}"
        );
    }
}

#[test]
fn additive_dag_matching_retains_multiplicity_without_expanding_occurrences() {
    use crate::kernel::{KernelTerm, KernelTermExport, KernelType, MachineBinaryOp};
    let ty = MachineIntegerType::Int32;
    let mut samples = Vec::new();
    for size in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut root =
            KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(993521));
        let other = KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(993522));
        for _ in 0..size {
            root =
                KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Add, [root.clone(), root]);
        }
        let context = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let (parts, constant) = retained_additive_parts(V::Shared(&root), ty);
            assert_eq!(constant, 0);
            assert_eq!(parts.len(), 1);
            assert_eq!(parts[0].1, num_bigint::BigUint::from(1u32) << size);
            assert!(
                !context
                    .bitvector_terms_equal_for_transport_views(V::Shared(&root), V::Shared(&other))
            );
            let query = crate::kernel::machine_integer::comparison::condition_for_operand_views(
                ty,
                CompareRelation::Equal,
                [V::Shared(&root), V::Shared(&other)],
            );
            assert_eq!(context.decide_boolean_operand(query.producer_view()), None);
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(samples.windows(2).all(|p| p[1] <= p[0] * 5), "{samples:?}");
}

#[test]
fn retained_transport_reuses_growing_prefixes_across_context_changes() {
    use crate::kernel::{KernelTerm, KernelTermExport, KernelType, MachineBinaryOp};
    let ty = MachineIntegerType::Int32;
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let variable =
            |n| KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(n));
        let mut root = variable(993531);
        let [a, b] = [variable(993532), variable(993533)];
        let mut context = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for step in 0..size {
                root = KernelTerm::machine_binary_shared(
                    ty,
                    MachineBinaryOp::Multiply,
                    [root.clone(), root],
                );
                let left = KernelTerm::machine_binary_shared(
                    ty,
                    MachineBinaryOp::Multiply,
                    [root.clone(), a.clone()],
                );
                let right = KernelTerm::machine_binary_shared(
                    ty,
                    MachineBinaryOp::Multiply,
                    [root.clone(), b.clone()],
                );
                context = context.assume_condition_field(
                    crate::kernel::test_terms::root_condition::int32_equal(
                        crate::kernel::test_terms::int32_var(Variable(994000 + step)),
                        crate::kernel::test_terms::int32_literal(7),
                    ),
                    true,
                );
                let _scope = context.enter_id_scope();
                assert!(!context.bitvector_terms_equal_for_transport_views(
                    V::Shared(&left),
                    V::Shared(&right)
                ));
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(samples.windows(2).all(|p| p[1] <= p[0] * 5), "{samples:?}");
}

#[test]
fn conditional_transport_reuses_shared_arms_and_requires_selected_equality() {
    use crate::kernel::{KernelTerm, KernelTermExport, KernelType};
    let ty = MachineIntegerType::Int32;
    let mut samples = Vec::new();
    for size in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let a = Variable(993531);
        let b = Variable(993532);
        let guard = crate::kernel::StoredConditionTerm::variable(Variable(993533)).kernel_operand();
        let mut left = KernelTerm::variable(KernelType::Program(ty.program_type()), a);
        let mut right = KernelTerm::variable(KernelType::Program(ty.program_type()), b);
        for _ in 0..size {
            left = KernelTerm::machine_if_shared(ty, [guard.clone(), left.clone(), left]);
            right = KernelTerm::machine_if_shared(ty, [guard.clone(), right.clone(), right]);
        }
        let empty = PureFactContext::new();
        let facts = empty.clone().assume_condition_field(
            crate::kernel::test_terms::root_condition::int32_equal(
                crate::kernel::test_terms::int32_var(a),
                crate::kernel::test_terms::int32_var(b),
            ),
            true,
        );
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(
                !empty
                    .bitvector_terms_equal_for_transport_views(V::Shared(&left), V::Shared(&right))
            );
            assert!(
                facts
                    .bitvector_terms_equal_for_transport_views(V::Shared(&left), V::Shared(&right))
            );
            assert!(
                !empty
                    .bitvector_terms_equal_for_transport_views(V::Shared(&left), V::Shared(&right))
            );
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(samples.windows(2).all(|p| p[1] <= p[0] * 5), "{samples:?}");
}
