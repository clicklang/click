// Scaling tests of `src/kernel/proof/equality_rewrite.rs` (module `tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::CompareRelation;

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.1s in the parallel gate"]
fn pointer_rewrite_integer_reads_preserves_state_kind_and_scales() {
    for same_block in [false, true] {
        let mut samples = Vec::new();
        for size in [4u64, 16, 64, 256] {
            let _session = VerificationSession::enter();
            let mut p = Address::symbolic(Variable(241_000));
            let mut q = Address::symbolic(Variable(241_001)).offset_by_bytes(3);
            if same_block {
                p.set_offset(AddressOffset::scale_int32(
                    OldMachineTerm::var(Variable(241_002)),
                    1,
                ));
                q.set_base(p.base.clone());
                q.set_offset(AddressOffset::scale_int32(
                    OldMachineTerm::var(Variable(241_003)),
                    1,
                ));
            }
            let cited = Proposition::condition_is(
                StoredConditionTerm::address_equal(&p.clone(), &q.clone()),
                true,
            );
            let mut memory = SymbolicMemory::new();
            let mut facts = PureFactStore::default().with_fact(cited.clone());
            for index in 0..size {
                memory = memory.store(
                    Address::symbolic(Variable(242_000 + index)),
                    crate::kernel::uint8(7),
                );
                facts = facts.with_fact(integer_equality(
                    IntegerTerm::var(Variable(244_000 + index)),
                    IntegerTerm::constant_i64(index as i64),
                ));
            }
            let defining = crate::kernel::ProgramPoint::starting_at(&SymbolicMemory::new());
            let observed = crate::kernel::ProgramPoint::starting_at(&memory);
            let read = |point: &crate::kernel::ProgramPoint, pointer: &Address, kind| {
                OldMachineTerm::var(crate::kernel::eval::load_variable_for_exact_cell(
                    point, pointer, kind, 1,
                ))
            };
            // Only the original cell has a value defined at the earlier point.
            // After rewriting the address, select its version at the observation.
            let source = OldMachineTerm::var(crate::kernel::load_variable_for_cell_with_origin(
                &defining,
                &p,
                LoadKind::UInt8,
                1,
                &observed,
            ));
            let target = read(&observed, &q, LoadKind::UInt8);
            let later = crate::kernel::ProgramPoint::starting_at(
                &memory.clone().store(q.clone(), crate::kernel::uint8(99)),
            );
            let other_memory_state = read(&later, &q, LoadKind::UInt8);
            let other_kind = read(&observed, &q, LoadKind::Int8);
            let mut work = 0;
            for ty in [
                MachineIntegerType::Int32,
                MachineIntegerType::UInt32,
                MachineIntegerType::Int64,
                MachineIntegerType::UInt64,
            ] {
                // A 32-bit observation of a byte load is the byte's own.
                let observation = |value: crate::kernel::MachineOperandView<'_>| {
                    IntegerTerm::from_machine(ty, value).unwrap()
                };
                // The rewritten goal states its comparison of an observation
                // and a constant in the one form, the native comparison.
                let observed_zero = |value: crate::kernel::MachineOperandView<'_>| {
                    crate::kernel::assumptions::canonical_observation_form(&integer_equality(
                        observation(value),
                        IntegerTerm::constant_i64(0),
                    ))
                };
                let goal = integer_equality(
                    observation(crate::kernel::MachineOperandView::Old(&source.clone())),
                    IntegerTerm::constant_i64(0),
                );
                let expected =
                    observed_zero(crate::kernel::MachineOperandView::Old(&target.clone()));
                let (checked, cost) = crate::instrumentation::measure_deterministic_work(|| {
                    facts.check_equality_rewrite(&goal, &cited)
                });
                let checked = checked.unwrap();
                assert_eq!(checked.proposition(), &expected);
                assert_ne!(
                    checked.proposition(),
                    &observed_zero(crate::kernel::MachineOperandView::Old(
                        &other_memory_state.clone()
                    ))
                );
                assert_ne!(
                    checked.proposition(),
                    &observed_zero(crate::kernel::MachineOperandView::Old(&other_kind.clone()))
                );
                assert!(
                    PureFactStore::default()
                        .check_equality_rewrite(&goal, &cited)
                        .is_err()
                );
                work += cost;
            }
            samples.push(work);
        }
        assert!(
            samples.windows(2).all(|pair| pair[0] == pair[1]),
            "{samples:?}"
        );
    }
}

/// Rewriting a field owner changes a typed read's address, not the
/// loaded value's legacy storage-relative offset. Exercise cold reads
/// with growing unrelated states and premises, plus ordinary indexing.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn pointer_read_rewrite_preserves_value_state_and_scales() {
    let mut samples = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let _session = crate::kernel::VerificationSession::enter();
        let owner = Address::symbolic(Variable(211_000));
        let alias = Address::new(
            AddressBase::Symbolic(Variable(211_001)),
            AddressOffset::scale_int32(OldMachineTerm::var(Variable(211_002)), 4),
        );
        let address = owner.offset_by_bytes(16);
        let alias_address = alias.offset_by_bytes(16);
        let cited = Proposition::condition_is(
            StoredConditionTerm::address_equal(&owner.clone(), &alias.clone()),
            true,
        );
        let mut facts = PureFactStore::default().with_fact(cited.clone());
        let mut memory = SymbolicMemory::new();
        for i in 0..size {
            memory = memory.store(
                Address::symbolic(Variable(220_000 + i)),
                crate::kernel::test_terms::int32_literal_value(7),
            );
            facts = facts.with_fact(equality(
                OldMachineTerm::var(Variable(230_000 + i)),
                OldMachineTerm::constant(i as u32),
            ));
        }
        let context = PureFactContext::new();
        let read = |memory: &SymbolicMemory, address: &Address| {
            let paths = crate::kernel::eval::evaluate_logical_memory_load_paths(
                memory,
                address.clone(),
                ProgramType::Int32Pointer,
                Default::default(),
                Vec::new(),
                &context,
            );
            let [path] = paths.as_slice() else {
                panic!("one logical read");
            };
            assert!(!path.facts.has_path_conditions() && path.obligations.is_empty());
            let crate::kernel::ExpressionOutcome::Value(ProgramValue::Pointer(value)) =
                &path.outcome
            else {
                panic!("typed pointer read");
            };
            value.address().clone()
        };
        let original = read(&memory, &address);
        let leaf = Address::symbolic(Variable(211_003));
        let goal = Proposition::condition_is(
            StoredConditionTerm::address_equal(&original.clone(), &leaf.clone()),
            true,
        );
        assert!(
            PureFactStore::default()
                .check_equality_rewrite(&goal, &cited)
                .is_err()
        );
        let ((rewritten, work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                facts.check_equality_rewrite(&goal, &cited).unwrap()
            })
        });
        let Some(([actual, rhs], true)) = rewritten.proposition().written_address_equality() else {
            panic!("full pointer equality retained");
        };
        assert_eq!(rhs, &leaf);
        assert_eq!(actual.offset, AddressOffset::constant(0));
        let expected = read(&memory, &alias_address);
        assert!(context.pointers_known_equal(actual, &expected));
        assert!(!ResourceContext::new().permits_memory_read(&alias_address, 8, &context));
        let replacement = Address::symbolic(Variable(211_004));
        let later = memory.clone().store(
            alias_address.clone(),
            ProgramValue::typed_pointer(replacement.clone(), ProgramType::Int32Pointer),
        );
        // A logical read can keep its recorded state even when its cell
        // names a known stored pointer.
        let later_read = read(&later, &alias_address);
        assert!(context.pointers_known_equal(&later_read, &replacement));
        assert!(!context.pointers_known_equal(actual, &replacement));
        // A read created after the store must rewrite to the new pointer,
        // while the previously rewritten read above retains its state.
        let stored_goal = Proposition::condition_is(
            StoredConditionTerm::address_equal(&read(&later, &address), &replacement.clone()),
            true,
        );
        let stored_rewrite = facts.check_equality_rewrite(&stored_goal, &cited).unwrap();
        let Some(([actual, rhs], true)) = stored_rewrite.proposition().written_address_equality()
        else {
            panic!("the comparison keeps the typed read from the store's state");
        };
        assert_eq!(actual, &later_read);
        assert_eq!(rhs, &replacement);
        // Scaling an ordinary integer forms an offset without naming a read.
        let index = OldMachineTerm::var(Variable(211_005));
        assert!(Address::loaded(&index).is_none());
        let indexed =
            owner.offset_by_int32_elements(crate::kernel::MachineOperandView::Old(&index));
        let arithmetic_goal = Proposition::condition_is(
            StoredConditionTerm::address_equal(&indexed, &leaf.clone()),
            true,
        );
        let arithmetic = facts
            .check_equality_rewrite(&arithmetic_goal, &cited)
            .unwrap();
        let expected_indexed =
            alias.offset_by_int32_elements(crate::kernel::MachineOperandView::Old(&index));
        assert_eq!(
            arithmetic.proposition(),
            &Proposition::condition_is(
                StoredConditionTerm::address_equal(&expected_indexed, &leaf),
                true,
            )
        );
        samples.push((work, map_work));
    }
    assert!(
        samples.iter().all(|sample| sample.0 <= samples[0].0 + 128),
        "{samples:?}"
    );
    assert!(
        samples.iter().all(|sample| sample.1 <= samples[0].1 + 1024),
        "{samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn native_equality_rewrite_preserves_wide_order_and_truth_value() {
    let x = OldMachineTerm::var(Variable(193_020));
    let y = OldMachineTerm::var(Variable(193_021));
    let cited = Proposition::condition_is(
        crate::kernel::StoredConditionTerm::from_written_machine_comparison(
            MachineIntegerType::Int64,
            CompareRelation::Equal,
            [
                crate::kernel::MachineOperandView::Old(&x),
                crate::kernel::MachineOperandView::Old(&y),
            ],
        ),
        true,
    );
    // The same immutable ambient sets exercise every order/truth case.
    // Build them once so fixture setup does not dominate this gate test.
    let fact_sets: Vec<_> = [0, 16, 64, 256, 1024]
        .into_iter()
        .map(|ambient| {
            let mut facts = PureFactStore::default().with_fact(cited.clone());
            for i in 0..ambient {
                facts = facts.with_fact(equality(
                    OldMachineTerm::var(Variable(194_000 + i)),
                    OldMachineTerm::constant(i as u32),
                ));
            }
            facts
        })
        .collect();
    use CompareRelation::{GreaterEqual, GreaterThan, LessEqual, LessThan};
    use MachineIntegerType::{Int64, UInt64};
    let comparisons = [Int64, UInt64].into_iter().flat_map(|format| {
        [LessThan, LessEqual, GreaterThan, GreaterEqual].map(|relation| (format, relation))
    });
    for (format, relation) in comparisons {
        let make = |left: &OldMachineTerm, right: &OldMachineTerm| {
            StoredConditionTerm::from_written_machine_comparison(
                format,
                relation,
                [
                    crate::kernel::MachineOperandView::Old(left),
                    crate::kernel::MachineOperandView::Old(right),
                ],
            )
        };
        let signed_min = OldMachineTerm::int64_constant(i64::MIN);
        let unsigned_max = OldMachineTerm::uint64_constant(u64::MAX);
        for bound in [
            OldMachineTerm::int64_constant(7),
            signed_min.clone(),
            unsigned_max.clone(),
        ] {
            // A type endpoint can decide the comparison. Interior bounds
            // still exercise exact substitution for every relation.
            let literal = match (format, relation) {
                (Int64, LessThan) if bound == signed_min => Some(false),
                (Int64, GreaterEqual) if bound == signed_min => Some(true),
                (UInt64, LessEqual) if bound == unsigned_max => Some(true),
                (UInt64, GreaterThan) if bound == unsigned_max => Some(false),
                _ => None,
            };
            let written = make(&y, &bound);
            let rewritten = match literal {
                Some(value) => StoredConditionTerm::constant(value),
                None => written.clone(),
            };
            for truth in [false, true] {
                let goal = Proposition::condition_is(make(&x, &bound), truth);
                let expected = Proposition::condition_is(rewritten.clone(), truth);
                assert!(
                    PureFactStore::default()
                        .check_equality_rewrite(&goal, &cited)
                        .is_err()
                );
                let forged = Proposition::condition_is(written.clone(), !truth);
                let mut costs = Vec::new();
                for facts in &fact_sets {
                    let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                        facts.check_equality_rewrite(&goal, &cited)
                    });
                    let mut checked = result.unwrap();
                    assert_eq!(
                        checked.proposition(),
                        &expected,
                        "{format:?} {relation:?} {bound:?}"
                    );
                    assert!(!checked.try_present_as(&forged));
                    if literal.is_some() {
                        let opposite = Proposition::condition_is(rewritten.clone(), !truth);
                        assert!(!checked.try_present_as(&opposite));
                    }
                    assert_eq!(checked.proposition(), &expected);
                    costs.push(work);
                }
                assert!(
                    costs[0] > 0 && costs.iter().all(|cost| *cost == costs[0]),
                    "{costs:?}"
                );
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.9s in the parallel gate"]
fn native_integer_bound_rewrite_is_dag_linear_and_budget_checked() {
    let x = OldMachineTerm::var(Variable(193_028));
    let y = OldMachineTerm::var(Variable(193_029));
    let cited = equality(x.clone(), y.clone());
    let make_term = |value: crate::kernel::MachineOperandView<'_>, depth| {
        let mut term: SharedIntegerTerm =
            IntegerTerm::from_machine(MachineIntegerType::UInt32, value)
                .unwrap()
                .into();
        for _ in 0..depth {
            term = IntegerTerm::add(term.as_ref().clone(), term.as_ref().clone()).into();
        }
        term
    };
    let condition = |term| {
        Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual
                .written(term, IntegerTerm::constant_i64(4294967295).into()),
            true,
        )
    };
    let mut depth_costs = Vec::new();
    for depth in [4, 8, 16, 32] {
        let goal = condition(make_term(
            crate::kernel::MachineOperandView::Old(&x.clone()),
            depth,
        ));
        let expected = condition(make_term(
            crate::kernel::MachineOperandView::Old(&y.clone()),
            depth,
        ));
        let mut ambient_costs = Vec::new();
        for ambient in [0, 16, 64, 256, 1024] {
            let mut facts = PureFactStore::default().with_fact(cited.clone());
            for i in 0..ambient {
                facts = facts.with_fact(equality(
                    OldMachineTerm::var(Variable(195_000 + i)),
                    OldMachineTerm::constant(i as u32),
                ));
            }
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                facts.check_equality_rewrite(&goal, &cited)
            });
            assert_eq!(result.unwrap().proposition(), &expected);
            ambient_costs.push(work);
        }
        assert!(
            ambient_costs[0] > 0 && ambient_costs.iter().all(|cost| *cost == ambient_costs[0]),
            "{ambient_costs:?}"
        );
        depth_costs.push(ambient_costs[0]);
    }
    assert!(depth_costs[3] <= depth_costs[0] * 10, "{depth_costs:?}");
    let facts = PureFactStore::default().with_fact(cited.clone());
    let result = crate::instrumentation::with_run_work_limit(0, || {
        facts.check_equality_rewrite(
            &condition(make_term(crate::kernel::MachineOperandView::Old(&x), 32)),
            &cited,
        )
    });
    let Err(refusal) = result else {
        panic!("an exhausted rewrite must not emit a partial refinement");
    };
    assert!(
        refusal.to_string().contains("exhausted its work budget"),
        "an exhausted rewrite reports its budget, not an absent equality: {refusal}"
    );
}

#[test]
fn integer_equality_rewrite_scales_with_selected_dag_not_ambient_facts() {
    let x = IntegerTerm::var(Variable(193_021));
    let y = IntegerTerm::var(Variable(193_022));
    let cited = integer_equality(x.clone(), y.clone());
    let mut costs = Vec::new();
    for size in [4usize, 16, 64, 256] {
        let mut facts = PureFactStore::default().with_fact(cited.clone());
        for i in 0..size {
            facts = facts.with_fact(integer_equality(
                IntegerTerm::var(Variable(194_000 + i as u64)),
                IntegerTerm::constant_i64(i as i64),
            ));
        }
        let small = integer_equality(IntegerTerm::multiply(x.clone(), x.clone()), y.clone());
        let (checked, work) = crate::instrumentation::measure_deterministic_work(|| {
            facts.check_equality_rewrite(&small, &cited)
        });
        checked.unwrap();
        costs.push(work);
        // Repeated squaring has exponentially many paths but a linear DAG.
        let mut term: SharedIntegerTerm = x.clone().into();
        for _ in 0..size {
            term = IntegerTerm::Multiply(term.clone(), term).into();
        }
        let goal = integer_equality(term.as_ref().clone(), y.clone());
        let (checked, work) = crate::instrumentation::measure_deterministic_work(|| {
            facts.check_equality_rewrite(&goal, &cited)
        });
        let checked = checked.unwrap();
        assert!(work <= 20 * size + 100, "size {size}: {work}");
        let Some((crate::kernel::IntegerComparisonOperator::Equal, [mut root, _], true)) =
            checked.proposition().written_integer_comparison()
        else {
            unreachable!()
        };
        for _ in 0..size {
            let IntegerTerm::Multiply(a, b) = root.as_ref() else {
                unreachable!()
            };
            assert_eq!(a.id(), b.id());
            root = a.clone();
        }
        assert_eq!(root.as_ref(), &y);
    }
    assert!(costs.iter().all(|work| *work == costs[0]), "{costs:?}");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn cited_read_rewrite_requires_unchanged_cells_and_its_named_premise() {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = Address::new("rewrite-selected-read".into(), AddressOffset::constant(0));
    // Three states on one path: `after` adds an unrelated block, so the
    // cell's last change is still `before`; `changed` stores to the cell.
    let before = crate::kernel::ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block("rewrite-selected-read", 4));
    let after = before.clone().with_memory_continuing(
        &before,
        before
            .memory()
            .clone()
            .with_block("local:rewrite-unrelated", 4),
    );
    let changed = after.clone().with_memory_continuing(
        &after,
        after.memory().clone().store(
            pointer.clone(),
            crate::kernel::test_terms::int32_literal_value(43),
        ),
    );
    let load = |state: &crate::kernel::ExecutionState| {
        let point = state.program_point();
        OldMachineTerm::read_named(
            point
                .unchanged_since(&pointer, 4)
                .unwrap_or_else(|| point.for_exact_read()),
            Box::new(pointer.clone()),
            crate::kernel::LoadKind::Int32,
        )
    };
    let premise = equality(load(&before), OldMachineTerm::constant(42));
    let goal = equality(load(&after), OldMachineTerm::constant(42));
    let mut costs = vec![];
    for size in [0u64, 16, 64, 256, 1024] {
        let mut facts = PureFactStore::from_ordered(std::slice::from_ref(&premise));
        for index in 0..size {
            facts = facts.with_fact(equality(
                OldMachineTerm::var(Variable(80_000 + index)),
                OldMachineTerm::constant(index as u32),
            ));
        }
        crate::kernel::eval::clear_load_canonicalization_caches();
        let (rewritten, work) = crate::instrumentation::measure_deterministic_work(|| {
            facts.check_equality_rewrite(&goal, &premise)
        });
        assert_eq!(
            rewritten.unwrap().proposition(),
            &Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(true), true)
        );
        assert!(
            facts
                .check_equality_rewrite(
                    &equality(load(&changed), OldMachineTerm::constant(42)),
                    &premise
                )
                .is_err()
        );
        costs.push(work);
    }
    // Include the cold read check in the baseline. Adding unrelated
    // equalities must not add any work to this named rewrite.
    assert!(
        costs[0] > 0 && costs.iter().all(|work| *work == costs[0]),
        "{costs:?}"
    );
    assert!(
        PureFactStore::default()
            .check_equality_rewrite(&goal, &premise)
            .is_err()
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn same_block_pointer_view_rewrite_preserves_span_and_selected_work() {
    let _session = crate::kernel::VerificationSession::enter();
    let source = AddressOffset::scale_int32(OldMachineTerm::var(Variable(192_920)), 1);
    let target = AddressOffset::scale_int32(OldMachineTerm::var(Variable(192_921)), 1);
    let cited = Proposition::condition_is(
        StoredConditionTerm::written_offset_equal(&source.clone(), &target.clone()),
        true,
    );
    let memory = SymbolicMemory::new().with_block("offset-view-rewrite", 8);
    let span = OldMachineTerm::var(Variable(192_922));
    let goal = Proposition::MemoryLoadable {
        point: Default::default(),
        memory: memory.clone(),
        base: Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::add(source, AddressOffset::constant(2)),
        ),
        bytes: crate::kernel::StoredMachineTerm::from_written_word(
            crate::kernel::MachineIntegerType::Int32,
            span.clone(),
        ),
        wide: false,
    };
    assert!(
        PureFactStore::default()
            .check_equality_rewrite(&goal, &cited)
            .is_err()
    );
    let false_equality = match &cited {
        Proposition::ConditionIs(condition, _) => {
            Proposition::condition_is(condition.clone(), false)
        }
        _ => unreachable!(),
    };
    let false_facts = PureFactStore::from_ordered(&[false_equality]);
    assert!(false_facts.check_equality_rewrite(&goal, &cited).is_err());
    let mut costs = Vec::new();
    for size in [0, 16, 64, 256, 1024] {
        let mut facts = PureFactStore::from_ordered(std::slice::from_ref(&cited));
        for index in 0..size {
            facts = facts.with_fact(equality(
                OldMachineTerm::var(Variable(210_000 + index)),
                OldMachineTerm::constant(index as u32),
            ));
        }
        let (rewritten, work) = crate::instrumentation::measure_deterministic_work(|| {
            facts.check_equality_rewrite(&goal, &cited).unwrap()
        });
        let Proposition::MemoryLoadable {
            memory: retained_state,
            base,
            bytes,
            ..
        } = rewritten.proposition()
        else {
            panic!("viewability changed kind")
        };
        assert_eq!(
            retained_state.diagnostic_identity(),
            memory.diagnostic_identity()
        );
        assert_eq!(base.base, AddressBase::ExternalArgument);
        assert_eq!(
            base.offset,
            AddressOffset::add(target.clone(), AddressOffset::constant(2))
        );
        assert_eq!(bytes.old_form(), &span);
        costs.push(work);
    }
    assert!(costs.iter().all(|cost| *cost == costs[0]), "{costs:?}");
}

#[test]
fn pointer_view_rewrite_preserves_state_span_and_ambient_scaling() {
    let _session = crate::kernel::VerificationSession::enter();
    let source = Address::symbolic(Variable(192_910));
    let target = Address::symbolic(Variable(192_911));
    let cited = Proposition::condition_is(
        StoredConditionTerm::address_equal(&source.clone(), &target.clone()),
        true,
    );
    let memory = SymbolicMemory::new().with_block("pointer-view-rewrite", 8);
    let span = OldMachineTerm::var(Variable(192_912));
    let goal = Proposition::MemoryLoadable {
        point: Default::default(),
        memory: memory.clone(),
        base: source,
        bytes: crate::kernel::StoredMachineTerm::from_written_word(
            crate::kernel::MachineIntegerType::Int32,
            span.clone(),
        ),
        wide: false,
    };
    assert!(
        PureFactStore::default()
            .check_equality_rewrite(&goal, &cited)
            .is_err()
    );
    let mut costs = Vec::new();
    for size in [0, 4, 16, 64, 256] {
        let mut facts = PureFactStore::from_ordered(std::slice::from_ref(&cited));
        for index in 0..size {
            facts = facts.with_fact(equality(
                OldMachineTerm::var(Variable(200_000 + index)),
                OldMachineTerm::constant(index as u32),
            ));
        }
        let (rewritten, work) = crate::instrumentation::measure_deterministic_work(|| {
            facts.check_equality_rewrite(&goal, &cited).unwrap()
        });
        let Proposition::MemoryLoadable {
            memory: retained_state,
            base,
            bytes,
            wide: false,
            ..
        } = rewritten.proposition()
        else {
            panic!("viewability changed kind")
        };
        assert_eq!(
            retained_state.diagnostic_identity(),
            memory.diagnostic_identity()
        );
        assert_eq!(base, &target);
        assert_eq!(bytes.old_form(), &span);
        costs.push(work);
    }
    assert!(costs.iter().all(|cost| *cost == costs[0]), "{costs:?}");
}

#[test]
fn pointer_rewrite_enters_scalar_calls_and_preserves_scope_and_states() {
    let variable = Variable(920);
    let source = Address::symbolic(variable);
    let target = Address::symbolic(Variable(921));
    let cited = Proposition::condition_is(
        StoredConditionTerm::written_pointer_equal(
            &Pointer::new(source.clone(), ProgramType::Int32Pointer),
            &Pointer::new(target.clone(), ProgramType::Int32Pointer),
        ),
        true,
    );
    let memory = SymbolicMemory::new().with_block("unchanged", 4);
    let goal_at = |pointer: Address, count: usize| {
        equality(
            OldMachineTerm::ClickFunctionApplication {
                name: "observes".into(),
                arguments: vec![
                    PureFunctionArgument::ArrayRef {
                        point: Some(crate::kernel::ProgramPoint::of_memory(&memory)),
                        pointer: ProgramValue::typed_pointer(pointer, ProgramType::Int32Pointer),
                        element_type: ProgramType::Int32,
                    };
                    count
                ],
                declared: crate::kernel::DeclaredResultType::int32(),
            },
            OldMachineTerm::constant(1),
        )
    };
    let facts = PureFactStore::from_ordered(std::slice::from_ref(&cited));
    let goal = goal_at(source.clone(), 1);
    assert_eq!(
        facts
            .check_equality_rewrite(&goal, &cited)
            .unwrap()
            .proposition(),
        &goal_at(target.clone(), 1)
    );
    assert!(
        PureFactStore::default()
            .check_equality_rewrite(&goal, &cited)
            .is_err()
    );
    // Quantifying the source binds every occurrence the equality could
    // rewrite; quantifying the target binds it as the quantifier's own bound
    // variable, so the rewritten target stays free.
    for (bound, rewrites) in [(variable, false), (Variable(921), true)] {
        let quantified = crate::kernel::quantifiers::test_forall(
            Default::default(),
            bound,
            Sort::ProgramPointer(ProgramType::Int32Pointer),
            goal.clone(),
        );
        assert_eq!(
            facts.check_equality_rewrite(&quantified, &cited).is_ok(),
            rewrites,
            "the equality rewrites only a free source"
        );
    }
    let displaced = Proposition::condition_is(
        StoredConditionTerm::address_equal(
            &source.with_offset(AddressOffset::constant(4)),
            &target.clone(),
        ),
        true,
    );
    assert!(
        PureFactStore::from_ordered(std::slice::from_ref(&displaced))
            .check_equality_rewrite(&goal, &displaced)
            .is_err(),
        "equality at an offset does not identify the whole pointer"
    );
    let costs = [16, 32, 64, 128].map(|size| {
        let goal = goal_at(source.clone(), size);
        let (checked, cost) = crate::instrumentation::measure_deterministic_work(|| {
            facts.check_equality_rewrite(&goal, &cited).unwrap()
        });
        assert_eq!(checked.proposition(), &goal_at(target.clone(), size));
        cost
    });
    assert!(costs[0] > 0);
    assert!(
        costs.windows(2).all(|pair| pair[1] <= 2 * pair[0] + 8),
        "scalar-call rewrite rescanned its argument list: {costs:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn checked_rewrite_does_not_scan_or_rebuild_ambient_facts() {
    let x = OldMachineTerm::var(Variable(921));
    let cited = equality(x.clone(), OldMachineTerm::constant(7));
    let goal = equality(x, OldMachineTerm::constant(9));
    let mut costs = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let mut facts = PureFactStore::default();
        for index in 0..size {
            facts = facts.with_fact(equality(
                OldMachineTerm::var(Variable(10_000 + index)),
                OldMachineTerm::constant(index as u32),
            ));
        }
        facts = facts.with_fact(cited.clone());
        super::super::super::take_fact_entry_counts();
        let (_, cost) = crate::instrumentation::measure_deterministic_work(|| {
            facts.check_equality_rewrite(&goal, &cited).unwrap()
        });
        assert_eq!(super::super::super::take_fact_entry_counts(), (0, 0));
        costs.push(cost);
    }
    assert!(costs[0] > 0);
    assert!(costs.windows(2).all(|pair| pair[0] == pair[1]), "{costs:?}");
}

#[test]
fn rewrite_capture_collection_does_not_visit_state_contents() {
    let free = Variable(41);
    let address = Variable(42);
    let mut costs = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let mut memory = SymbolicMemory::new();
        for i in 0..size {
            memory = memory.store(
                Address::symbolic(Variable(100_000 + i)),
                crate::kernel::test_terms::int32_variable_value(200_000 + i),
            );
        }
        let equality = Proposition::condition_is(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    crate::kernel::MachineOperandView::Old(&OldMachineTerm::var(free)),
                    crate::kernel::MachineOperandView::Old(&OldMachineTerm::read_named(
                        ProgramPoint::at(&(crate::kernel::intern_memory(memory))),
                        Box::new(Address::symbolic(address)),
                        crate::kernel::LoadKind::Int32,
                    )),
                ],
            ),
            true,
        );
        let (variables, work) = crate::instrumentation::measure_deterministic_work(|| {
            rewrite_equality_variables(&equality).unwrap()
        });
        assert_eq!(variables, BTreeSet::from([free, address]));
        costs.push(work);
    }
    assert!(costs.windows(2).all(|pair| pair[0] == pair[1]), "{costs:?}");
}

#[test]
fn rewrite_integer_application_endpoint_keeps_byte_state_and_ignores_its_contents() {
    let mut costs = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let _session = crate::kernel::VerificationSession::enter();
        let index = OldMachineTerm::var(Variable(47));
        let replacement = OldMachineTerm::constant(9);
        let equality = Proposition::condition_is(
            StoredConditionTerm::int32_equal(index.clone(), replacement.clone()),
            true,
        );
        let mut memory = SymbolicMemory::new();
        for i in 0..size {
            memory = memory.store(
                Address::symbolic(Variable(300000 + i)),
                crate::kernel::test_terms::int32_literal_value(i as u32),
            );
        }
        let array = PureFunctionArgument::ArrayRef {
            point: Some(crate::kernel::ProgramPoint::of_memory(&memory)),
            pointer: ProgramValue::typed_pointer(
                Address::symbolic(Variable(48)),
                ProgramType::UInt8Pointer,
            ),
            element_type: ProgramType::UInt8,
        };
        let application = |endpoint| {
            IntegerTerm::PureFunctionApplication(SharedPureApplication::intern(
                "prefix".into(),
                vec![
                    array.clone(),
                    PureFunctionArgument::Value(crate::kernel::int32(endpoint)),
                ],
            ))
        };
        let goal = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal
                .condition(application(index.clone()), application(replacement.clone())),
            true,
        );
        let expected = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal.condition(
                application(replacement.clone()),
                application(replacement.clone()),
            ),
            true,
        );
        let facts = PureFactStore::from_ordered(std::slice::from_ref(&equality));
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            facts
                .check_equality_rewrite(&goal, &equality)
                .map(|checked| checked.proposition().clone())
        });
        assert_eq!(result.unwrap(), expected);
        costs.push(work);
    }
    assert!(
        costs[0] > 0 && costs.iter().all(|work| *work == costs[0]),
        "{costs:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn checked_integer_rewrite_is_exact_and_ignores_unrelated_facts() {
    let x: SharedIntegerTerm = IntegerTerm::var(Variable(187_001)).into();
    let y: SharedIntegerTerm = IntegerTerm::var(Variable(187_002)).into();
    let eq = |a, b| {
        Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal.written(a, b),
            true,
        )
    };
    let cited = eq(x.clone(), y.clone());
    let goal = eq(
        IntegerTerm::TruncatingQuotient(x.clone(), IntegerTerm::constant_i64(2).into()).into(),
        y.clone(),
    );
    let expected = eq(
        IntegerTerm::TruncatingQuotient(y.clone(), IntegerTerm::constant_i64(2).into()).into(),
        y.clone(),
    );
    assert!(
        PureFactStore::default()
            .check_equality_rewrite(&goal, &cited)
            .is_err()
    );
    let mut costs = Vec::new();
    for size in [4u64, 16, 64, 256] {
        let mut facts = PureFactStore::default();
        for index in 0..size {
            facts = facts.with_fact(eq(
                IntegerTerm::var(Variable(188_000 + index)).into(),
                IntegerTerm::constant_i64(index as i64).into(),
            ));
        }
        // Admission may use the reversed exact fact; rewriting follows the cited direction.
        facts = facts.with_fact(eq(y.clone(), x.clone()));
        let (checked, work) = crate::instrumentation::measure_deterministic_work(|| {
            facts.check_equality_rewrite(&goal, &cited)
        });
        assert_eq!(checked.unwrap().proposition(), &expected);
        costs.push(work);
        assert!(
            facts
                .check_equality_rewrite(&goal, &eq(x.clone(), IntegerTerm::constant_i64(42).into()))
                .is_err()
        );
    }
    assert!(costs.windows(2).all(|pair| pair[0] == pair[1]), "{costs:?}");
    let captured = crate::kernel::quantifiers::test_forall(
        Default::default(),
        Variable(187_001),
        Sort::Integer,
        goal.clone(),
    );
    assert!(
        PureFactStore::default()
            .with_fact(cited.clone())
            .check_equality_rewrite(&captured, &cited)
            .is_err()
    );
    let mut false_equality = cited.clone();
    if let Proposition::ConditionIs(_, truth) = &mut false_equality {
        *truth = false;
    }
    assert!(
        PureFactStore::default()
            .with_fact(false_equality.clone())
            .check_equality_rewrite(&goal, &false_equality)
            .is_err()
    );
}

#[test]
fn integer_observation_rewrite_work_tracks_selected_comparison_leaves() {
    let word = OldMachineTerm::var(Variable(74_201));
    let source: SharedIntegerTerm = IntegerTerm::from_machine(
        MachineIntegerType::UInt64,
        crate::kernel::MachineOperandView::Old(&word.clone()),
    )
    .unwrap()
    .into();
    let target: SharedIntegerTerm = IntegerTerm::var(Variable(74_202)).into();
    let cited = Proposition::condition_is(
        crate::kernel::IntegerComparisonOperator::Equal.written(source, target.clone()),
        true,
    );
    let leaf = Proposition::condition_is(
        observed_old_condition(
            MachineIntegerType::UInt64,
            1,
            word,
            observed_native_bound(MachineIntegerType::UInt64),
        ),
        true,
    );
    let samples = [8usize, 16, 32, 64].map(|size| {
        let mut goal = leaf.clone();
        for _ in 1..size {
            goal = Proposition::And(Box::new(goal), Box::new(leaf.clone()));
        }
        let (rewritten, work) = crate::instrumentation::measure_deterministic_work(|| {
            rewrite_with_admitted_equality(&goal, &cited).unwrap()
        });
        let mut pending = vec![&rewritten];
        let mut leaves = 0;
        while let Some(proposition) = pending.pop() {
            match proposition {
                Proposition::And(left, right) => {
                    pending.push(left);
                    pending.push(right);
                }
                condition_source_0 @ Proposition::ConditionIs(_, true)
                    if let Some((
                        crate::kernel::IntegerComparisonOperator::LessEqual,
                        [left, right],
                        _,
                    )) = condition_source_0.written_integer_comparison() =>
                {
                    assert_eq!(left, target);
                    assert_eq!(right.as_ref(), &IntegerTerm::constant_i64(10));
                    leaves += 1;
                }
                _ => panic!("a selected native comparison lost its observed rewrite"),
            }
        }
        assert_eq!(leaves, size);
        assert!(work <= 128 * size + 256, "{size}: {work} work");
        work
    });
    for pair in samples.windows(2) {
        assert!(
            pair[1] > pair[0] && pair[1] <= 2 * pair[0] + 32,
            "{samples:?}"
        );
    }
}

fn pointer_read_chain_rewrite_work(
    depth: usize,
    repeats: usize,
    cells: u64,
    native: bool,
    hit: bool,
) -> usize {
    let _session = VerificationSession::enter();
    let from = Address::new(
        AddressBase::ExternalArgument,
        AddressOffset::scale_int32(OldMachineTerm::var(Variable(998_950)), 8),
    );
    let to = Address::new(
        AddressBase::ExternalArgument,
        AddressOffset::scale_int32(OldMachineTerm::var(Variable(998_951)), 8),
    );
    let mut memory = SymbolicMemory::new();
    for index in 0..cells {
        memory = memory.store(
            Address::new(
                AddressBase::Temporary(999_000 + index),
                AddressOffset::constant(0),
            ),
            ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(7u32.into())),
        );
    }
    let site = crate::kernel::ExecutionState::new()
        .with_memory(memory)
        .program_point();
    let read = |address: &Address| {
        let bytes = crate::kernel::C_POINTER_BYTE_WIDTH;
        let point = site.unchanged_since(address, bytes).unwrap();
        if native {
            crate::kernel::Load::at(point, address).address()
        } else {
            Address::symbolic(crate::kernel::eval::mint_load_variable_at(
                &point,
                address,
                LoadKind::Int32,
                &site,
                bytes,
            ))
        }
    };
    let mut input = from.clone();
    for _ in 0..depth {
        input = read(&input);
    }
    let rewrite = |address: &Address| {
        if hit && address == &from {
            to.clone()
        } else {
            address.clone()
        }
    };
    let (outputs, work) = crate::instrumentation::measure_deterministic_work(|| {
        let cache = PointerReadRewrites::default();
        (0..repeats)
            .map(|index| {
                rewrite_through_loaded_address_base(
                    &input.clone().offset_by_bytes(index as u32),
                    &rewrite,
                    &cache,
                )
            })
            .collect::<Vec<_>>()
    });
    if hit {
        let mut expected = to;
        for _ in 0..depth {
            expected = read(&expected);
        }
        for (index, output) in outputs.into_iter().enumerate() {
            assert_eq!(output, Some(expected.clone().offset_by_bytes(index as u32)));
        }
    } else {
        assert!(outputs.iter().all(Option::is_none));
    }
    work
}

#[test]
fn pointer_read_chain_rewrites_scale_with_selected_definitions() {
    for native in [false, true] {
        let samples = [8, 16, 32, 64]
            .map(|depth| pointer_read_chain_rewrite_work(depth, 1, 16, native, true));
        assert!(samples[0] > 0);
        assert!(
            samples
                .windows(3)
                .all(|p| p[2] - p[1] <= 2 * (p[1] - p[0]) + 8),
            "{native}: {samples:?}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.8s in the parallel gate"]
fn pointer_read_chain_rewrites_share_hits_and_misses() {
    for native in [false, true] {
        for hit in [false, true] {
            let samples = [1, 4, 16, 64]
                .map(|repeats| pointer_read_chain_rewrite_work(64, repeats, 16, native, hit));
            assert!(samples[0] > 0);
            for (repeats, work) in [1, 4, 16, 64].into_iter().zip(samples) {
                assert!(
                    work <= samples[0] + 16 * repeats,
                    "native={native} hit={hit}: {samples:?}"
                );
            }
        }
    }
}

#[test]
fn pointer_read_chain_rewrites_ignore_surrounding_storage() {
    for native in [false, true] {
        let samples = [1, 16, 64, 256]
            .map(|cells| pointer_read_chain_rewrite_work(16, 1, cells, native, true));
        assert!(samples[0] > 0);
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 64),
            "{native}: {samples:?}"
        );
    }
}

#[test]
fn machine_readings_of_selected_integer_facts_ignore_ambient_facts() {
    let mut samples = Vec::new();
    for size in [4u64, 64, 256, 1024] {
        let _session = VerificationSession::enter();
        let ty = MachineIntegerType::UInt64;
        let n = OldMachineTerm::var(Variable(249_000));
        let r = OldMachineTerm::var(Variable(249_001));
        let observe = |word: crate::kernel::MachineOperandView<'_>| {
            IntegerTerm::from_machine(ty, word).unwrap()
        };
        let difference = IntegerTerm::subtract(
            observe(crate::kernel::MachineOperandView::Old(&n.clone())),
            observe(crate::kernel::MachineOperandView::Old(&r.clone())),
        );
        let bound = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessThan.condition(
                difference.clone(),
                observe(crate::kernel::MachineOperandView::Old(&n.clone())),
            ),
            true,
        );
        let range = Proposition::condition_is(
            StoredConditionTerm::uint64_less_equal(r.clone(), n.clone()),
            true,
        );
        let equality = integer_equality(
            difference,
            observe(crate::kernel::MachineOperandView::Old(&n.clone())),
        );
        let word = OldMachineTerm::uint64_subtract(n.clone(), r.clone());
        let goal =
            Proposition::condition_is(StoredConditionTerm::uint64_less_than(word, n.clone()), true);
        let mut facts = PureFactStore::default().with_fact(equality.clone());
        for index in 0..size {
            facts = facts.with_fact(Proposition::Predicate {
                name: format!("unrelated_machine_reading_{index}"),
                arguments: vec![],
            });
        }
        let no_range = facts.clone();
        let facts = facts.with_fact(range);
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                assert!(no_range.shared_operation_reading(&bound).is_none());
                let Proposition::ConditionIs(condition, truth) = &goal else {
                    unreachable!()
                };
                let shared_goal =
                    crate::kernel::machine_integer::comparison::comparison_field_view(
                        condition.producer_view(),
                        *truth,
                    )
                    .unwrap()
                    .integer_condition();
                assert_eq!(
                    facts.shared_operation_reading(&bound),
                    Some(Proposition::condition_is(shared_goal, true))
                );
                let rewritten = facts.check_equality_rewrite(&goal, &equality).unwrap();
                assert_eq!(
                    rewritten.proposition(),
                    &Proposition::condition_is(
                        StoredConditionTerm::uint64_less_than(n.clone(), n.clone()),
                        true,
                    )
                );
                assert!(
                    PureFactStore::default()
                        .check_equality_rewrite(&goal, &equality)
                        .is_err()
                );
            })
        });
        samples.push((work, map_work));
    }
    assert!(
        samples[3].0 <= samples[0].0 * 2 + 32,
        "ambient scan: {samples:?}"
    );
    assert!(
        samples[3].1 <= samples[0].1 * 4 + 64,
        "ambient map scan: {samples:?}"
    );
}

#[test]
fn modular_integer_rewrite_work_tracks_the_cited_expression() {
    let mut samples = Vec::new();
    for depth in [2u64, 4, 8, 16] {
        let _session = VerificationSession::enter();
        let ty = MachineIntegerType::UInt64;
        let n = OldMachineTerm::var(Variable(250_000));
        let target = OldMachineTerm::var(Variable(250_001));
        let observe = |word: crate::kernel::MachineOperandView<'_>| {
            IntegerTerm::from_machine(ty, word).unwrap()
        };
        let mut exact = observe(crate::kernel::MachineOperandView::Old(&n.clone()));
        let mut word = n.clone();
        for index in 0..depth {
            let operand = OldMachineTerm::var(Variable(251_000 + index));
            exact = IntegerTerm::subtract(
                exact,
                observe(crate::kernel::MachineOperandView::Old(&operand.clone())),
            );
            word = OldMachineTerm::uint64_subtract(word, operand);
        }
        let cited = integer_equality(
            exact,
            observe(crate::kernel::MachineOperandView::Old(&target.clone())),
        );
        let facts = PureFactStore::default().with_fact(cited.clone());
        let goal =
            Proposition::condition_is(StoredConditionTerm::uint64_less_than(word, n.clone()), true);
        let (checked, work) = crate::instrumentation::measure_deterministic_work(|| {
            facts.check_equality_rewrite(&goal, &cited)
        });
        assert_eq!(
            checked.unwrap().proposition(),
            &Proposition::condition_is(StoredConditionTerm::uint64_less_than(target, n), true,)
        );
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1] <= pair[0] * 3 + 64,
            "rewrite grew superlinearly: {samples:?}"
        );
    }
}

#[test]
fn shared_vacuous_sign_cast_equalities_only_inspect_roots() {
    let mut samples = Vec::new();
    for depth in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let signed = MachineIntegerType::Int32;
        let unsigned = MachineIntegerType::UInt32;
        let mut root = KernelTerm::variable(
            KernelType::Program(signed.program_type()),
            Variable(1007191),
        );
        for _ in 0..depth {
            root = KernelTerm::machine_binary_shared(
                signed,
                MachineBinaryOp::Add,
                [root.clone(), root],
            );
        }
        let cast = KernelTerm::machine_cast_shared(
            MachineCastSpelling::Generic,
            signed,
            unsigned,
            root.clone(),
        );
        let observation = |ty, term: KernelTerm| {
            IntegerTerm::Machine(
                SharedMachineIntegerTerm::from_shared(ty, term.with_machine_observation_type(ty))
                    .unwrap(),
            )
        };
        let cast = observation(unsigned, cast);
        let word = observation(unsigned, root.clone());
        let signed_value = observation(signed, root);
        let forward = integer_equality(cast.clone(), word.clone());
        let reverse = integer_equality(word, cast.clone());
        let different_formats = integer_equality(cast, signed_value);
        let before = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(equality_is_vacuous(&forward));
            assert!(equality_is_vacuous(&reverse));
            assert!(!equality_is_vacuous(&different_formats));
        });
        assert_eq!(KernelTermExport::machine_export_count(), before);
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work == samples[0]),
        "{samples:?}"
    );
}

#[test]
fn retained_pointer_index_rewrite_scales_with_distinct_nodes() {
    let mut costs = Vec::new();
    for size in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let x = OldMachineTerm::var(Variable(1081301));
        let y = OldMachineTerm::var(Variable(1081302));
        let mut root = KernelTerm::retained_machine_operand(ty, MachineOperandView::Old(&x));
        for _ in 0..size {
            root =
                KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Add, [root.clone(), root]);
        }
        let index = SharedMachineIntegerTerm::from_shared(ty, root).unwrap();
        let pointer = Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::int32_scaled(index.clone(), 4),
        );
        let goal = Proposition::condition_is(
            StoredConditionTerm::address_equal(
                &pointer.clone(),
                &Address::symbolic(Variable(1081303)),
            ),
            true,
        );
        let equality =
            Proposition::condition_is(StoredConditionTerm::int32_equal(x, y.clone()), true);
        let facts = PureFactStore::default().with_fact(equality.clone());
        let exports = KernelTermExport::machine_export_count();
        let (rewritten, work) = crate::instrumentation::measure_deterministic_work(|| {
            facts.check_equality_rewrite(&goal, &equality)
        });
        assert_ne!(rewritten.unwrap().proposition(), &goal);
        let (substituted, substitution_work) =
            crate::instrumentation::measure_deterministic_work(|| {
                crate::kernel::reasoning::substitute_bitvector_variable_in_pointer(
                    &pointer,
                    Variable(1081301),
                    &crate::kernel::proof::term_rewrite::written_replacement_root(&y),
                )
            });
        assert_ne!(substituted, pointer);
        assert!(!index.has_boxed_operand());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        costs.push(work + substitution_work);
    }
    assert!(costs[1] <= costs[0] * 5 + 100, "{costs:?}");
    assert!(costs[2] <= costs[1] * 5 + 100, "{costs:?}");
}

/// A reverse-direction rewrite used to rebuild every selected premise before
/// checking the explicitly available opposite orientation. Neither orientation,
/// including one selected from a conjunction, may reconstruct a fact context.
#[test]
fn selected_rewrite_premises_never_rebuild_a_context() {
    let eq = |a: u64, b: u64| {
        Proposition::condition_is(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    crate::kernel::MachineOperandView::Old(&OldMachineTerm::var(Variable(a))),
                    crate::kernel::MachineOperandView::Old(&OldMachineTerm::var(Variable(b))),
                ],
            ),
            true,
        )
    };
    for n in [4_u64, 16, 64] {
        let _session = VerificationSession::enter();
        for conjunction in [false, true] {
            let mut available = (0..n)
                .map(|i| eq(100 + 2 * i, 101 + 2 * i))
                .collect::<Vec<_>>();
            let premise = eq(1, 2);
            available.push(if conjunction {
                Proposition::And(Box::new(premise), Box::new(eq(4, 5)))
            } else {
                premise
            });
            let before = crate::kernel::reasoning::path_facts::context_rebuild_entries();
            for (from, to) in [(1, 2), (2, 1)] {
                let result =
                    rewrite_proposition_by_exact_equality(&eq(from, 3), &eq(from, to), &available)
                        .unwrap();
                assert_eq!(result, eq(to, 3));
            }
            assert!(
                rewrite_proposition_by_exact_equality(&eq(6, 3), &eq(6, 7), &available).is_err()
            );
            assert_eq!(
                crate::kernel::reasoning::path_facts::context_rebuild_entries() - before,
                0,
                "n={n}, conjunction={conjunction}: selected rewrite rebuilt its premise context"
            );
        }
    }
}

#[test]
fn selected_rewrite_does_not_discover_a_load_equality_chain() {
    let _session = VerificationSession::enter();
    let x = OldMachineTerm::var(Variable(800_001));
    let y = OldMachineTerm::var(Variable(800_002));
    let read = OldMachineTerm::read_named(
        ProgramPoint::at(&(intern_memory(SymbolicMemory::new()))),
        Box::new(Address::symbolic(Variable(800_003))),
        crate::kernel::LoadKind::Int32,
    );
    let eq = |a: OldMachineTerm, b: OldMachineTerm| {
        Proposition::condition_is(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    crate::kernel::MachineOperandView::Old(&a),
                    crate::kernel::MachineOperandView::Old(&b),
                ],
            ),
            true,
        )
    };
    let premises = [eq(x.clone(), read.clone()), eq(read.clone(), y.clone())];
    let goal = eq(x.clone(), OldMachineTerm::constant(9));
    assert!(rewrite_proposition_by_exact_equality(&goal, &eq(x, y.clone()), &premises).is_err());
    let first = rewrite_proposition_by_exact_equality(&goal, &premises[0], &premises).unwrap();
    let second = rewrite_proposition_by_exact_equality(&first, &premises[1], &premises).unwrap();
    assert_eq!(second, eq(y, OldMachineTerm::constant(9)));
}

#[test]
fn reflexive_address_rewrite_keeps_shared_offsets() {
    let mut samples = Vec::new();
    for depth in [8, 32, 96] {
        let _session = VerificationSession::enter();
        let mut offset = KernelAddressOffset::Variable(Variable(982817))
            .into_shared()
            .unwrap();
        for _ in 0..depth {
            offset = KernelAddressOffset::Add([offset.clone(), offset])
                .into_shared()
                .unwrap();
        }
        let base = Address::symbolic(Variable(982818));
        let address = SharedAddress::new(base.shared().block(), offset.clone());
        let goal = Proposition::condition_is(StoredConditionTerm::constant(true), true);
        let mut sample = 0;
        for root in [
            KernelTerm::address_equal_raw([address.clone(), address]),
            KernelTerm::address_offset_equal_raw([offset.clone(), offset]),
        ] {
            let condition = StoredConditionTerm::from_root(root.clone()).unwrap();
            let premise = Proposition::condition_is(condition.clone(), true);
            let negated = Proposition::condition_is(condition, false);
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                assert_eq!(
                    rewrite_proposition_by_exact_equality(&goal, &premise, &[]).unwrap(),
                    goal
                );
                assert_eq!(reverse_equality(&premise), Some(premise.clone()));
                assert!(reverse_equality(&negated).is_none());
                assert!(!equality_is_vacuous(&negated));
            });
            assert!(!root.has_cached_native_argument());
            sample += work;
        }
        samples.push(sample);
    }
    assert!(samples.windows(2).all(|w| w[0] == w[1]), "{samples:?}");
}
