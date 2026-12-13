// Scaling tests of `src/kernel/search/proposition_search.rs` (module `condition_premise_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::binary_node;

// TODO(M5-delete): these regressions measure written inputs: filing written
// arithmetic, written reads, and `load_variable_for_term` (eval lane).
fn word(index: u64) -> OldMachineTerm {
    OldMachineTerm::var(Variable(index))
}
use crate::kernel::{CompareRelation, MachineIntegerType};

#[test]
fn refused_integer_equality_does_not_rebuild_connected_order_facts() {
    let left = IntegerTerm::var(Variable(791_001));
    let right = IntegerTerm::var(Variable(791_002));
    let goal = Proposition::condition_is(
        crate::kernel::IntegerComparisonOperator::Equal.written(left.clone().into(), right.into()),
        true,
    );
    for size in [4u64, 16, 64, 256] {
        let mut context = PureFactContext::new();
        for index in 0..size {
            let sum = IntegerTerm::add(left.clone(), IntegerTerm::var(Variable(792_000 + index)));
            context = context.assume_condition_field(
                crate::kernel::IntegerComparisonOperator::LessEqual
                    .condition(IntegerTerm::constant_i64(0), sum),
                true,
            );
        }
        // `close()` is slow part, and its condition match reads each fact a
        // bounded number of times; rebuilding the connected order facts per
        // fact would be quadratic.
        let (derivation, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::search::ProofSearch::derive_solve_proposition(&(context), &goal)
        });
        assert!(derivation.is_none());
        let bound = 512 + 4 * size as usize;
        assert!(work <= bound, "{size} connected order facts: {work} work");
    }
}

#[test]
fn wide_condition_index_construction_charges_its_variable_entries() {
    let mut samples = Vec::new();
    for size in [4, 8, 16, 32] {
        let mut terms = (0..size)
            .map(|index| word(40_000 + (size * 100 + index) as u64))
            .collect::<Vec<_>>();
        while terms.len() > 1 {
            terms = terms
                .chunks(2)
                .map(|pair| {
                    if pair.len() == 1 {
                        pair[0].clone()
                    } else {
                        binary_node!(Int32, Add, pair[0].clone(), pair[1].clone())
                    }
                })
                .collect();
        }
        // Keep the expression as a written input. The measured charge here is
        // filing its variable entries, independently of shared arithmetic traversal.
        let sum = terms.pop().unwrap();
        let condition =
            crate::kernel::StoredConditionTerm::written_machine_comparison_with_raw_reads(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [&sum, &OldMachineTerm::constant(0)].map(crate::kernel::MachineOperandView::Old),
            );
        let ((context, work), events) = crate::instrumentation::collect(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                PureFactContext::new().assume_condition_field(condition, true)
            })
        });
        assert_eq!(
            context
                .condition_fact_pairs(crate::kernel::search::SearchPermission::new())
                .count(),
            1
        );
        let index_work = events
            .into_iter()
            .filter_map(|event| {
                if let crate::instrumentation::VerificationEvent::OperationFinished {
                    name,
                    work,
                    ..
                } = event
                {
                    (name == "condition variable indexing").then_some(work)
                } else {
                    None
                }
            })
            .sum::<usize>();
        // The existing context-entry charge covers the first variable.
        assert_eq!(index_work, size - 1);
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] * 3),
        "{samples:?}"
    );
}

#[test]
fn state_condition_index_builds_once_and_survives_scalar_updates() {
    let mut cold_samples = Vec::new();
    let mut warm_samples = Vec::new();
    for size in [8, 16, 32, 64] {
        let (mut context, goal) = chain(8, 0);
        let memory = intern_memory(SymbolicMemory::new().with_block("other", size as u32 * 4));
        for index in 0..size {
            let condition = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    crate::kernel::MachineOperandView::Old(&word(20_000 + index as u64)),
                    crate::kernel::MachineOperandView::Old(&OldMachineTerm::read_named(
                        ProgramPoint::at(&memory),
                        Box::new(Address::new(
                            "other".into(),
                            AddressOffset::constant(index as i64 * 4),
                        )),
                        crate::kernel::LoadKind::Int32,
                    )),
                ],
            );
            context = context.assume_condition_field(condition, true);
        }
        let (selected, cold) = crate::instrumentation::measure_deterministic_work(|| {
            connected_condition_premises(&context, &goal, false).unwrap()
        });
        assert_eq!(selected.len(), 8);
        let (_, warm) = crate::instrumentation::measure_deterministic_work(|| {
            connected_condition_premises(&context, &goal, false).unwrap()
        });
        assert!(
            cold >= warm + size,
            "state construction must be charged: {cold}, {warm}"
        );
        cold_samples.push(cold);
        warm_samples.push(warm);
        let scalar_branch = context
            .clone()
            .assume_condition_field(order(30_000, 30_001), true);
        let (_, branch_work) = crate::instrumentation::measure_deterministic_work(|| {
            connected_condition_premises(&scalar_branch, &goal, false).unwrap()
        });
        assert_eq!(
            branch_work, warm,
            "scalar insertion must share the completed state index"
        );
        let extra = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            [
                crate::kernel::MachineOperandView::Old(&word(90_000)),
                crate::kernel::MachineOperandView::Old(&OldMachineTerm::read_named(
                    ProgramPoint::at(&memory),
                    Box::new(Address::new("other".into(), AddressOffset::constant(0))),
                    crate::kernel::LoadKind::Int32,
                )),
            ],
        );
        let extended = scalar_branch.assume_condition_field(extra, true);
        let (selected, extended_work) = crate::instrumentation::measure_deterministic_work(|| {
            connected_condition_premises(&extended, &goal, false).unwrap()
        });
        assert_eq!(selected.len(), 8);
        assert!(
            extended_work > warm && extended_work <= warm + 8,
            "state insertion must apply only its delta: {extended_work}, {warm}"
        );
        eprintln!("state bucket {size}: cold {cold}, warm {warm}");
    }
    assert!(
        warm_samples.iter().all(|work| *work == warm_samples[0]),
        "{warm_samples:?}"
    );
    assert!(
        cold_samples.windows(2).all(|pair| pair[1] <= pair[0] * 3),
        "{cold_samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4.8s in the parallel gate"]
fn connected_condition_selection_scales_linearly_in_chain_and_context() {
    for grow_chain in [false, true] {
        let mut samples = Vec::new();
        let mut complete = Vec::new();
        for size in [8, 16, 32, 64] {
            // Kernel interning is thread-local. Give every sample the same
            // cold tables instead of comparing the first run with warmed runs.
            let (work, total) = std::thread::spawn(move || {
                let length = if grow_chain { size } else { 8 };
                let (context, goal) = chain(length, size * 4);
                let (selected, work) = crate::instrumentation::measure_deterministic_work(|| {
                    connected_condition_premises(&context, &goal, false).unwrap()
                });
                assert_eq!(selected.len(), length);
                assert!(
                    work >= length && work <= 16 * (length + size * 4),
                    "{length}: {work}"
                );
                let (proof, total) = crate::instrumentation::measure_deterministic_work(|| {
                    crate::kernel::search::ProofSearch::derive_atomic_proposition(&(context), &goal)
                        .expect("connected order chain proves goal")
                });
                assert!(proof.check(&context));
                assert_eq!(proof.context_premises().len(), length);
                eprintln!(
                    "chain {length}, unrelated {}: selection {work}, complete {total}",
                    size * 4
                );
                // Every link is necessary: a chain without it neither checks
                // the certificate nor proves the goal.
                for index in 1..=length as u64 {
                    let weakened = (1..=length as u64)
                        .filter(|link| *link != index)
                        .fold(PureFactContext::new(), |weakened, link| {
                            weakened.assume_condition_field(chain_fact(link), true)
                        });
                    assert!(!proof.check(&weakened));
                    if index == length as u64 / 2 {
                        assert!(
                            crate::kernel::search::ProofSearch::derive_atomic_proposition(
                                &weakened, &goal
                            )
                            .is_none()
                        );
                    }
                }
                (work, total)
            })
            .join()
            .expect("condition scaling sample");
            samples.push(work);
            complete.push(total);
        }
        if !grow_chain {
            assert!(
                samples.iter().all(|work| *work == samples[0]),
                "{samples:?}"
            );
            assert!(
                complete.iter().all(|work| *work == complete[0]),
                "{complete:?}"
            );
        }
        for curve in [&samples, &complete] {
            for pair in curve.windows(2) {
                assert!(pair[1] <= pair[0] * 3, "{curve:?}");
            }
        }
    }
}

#[test]
fn covering_loadability_avoids_unrelated_adjacency_search() {
    let mut samples = Vec::new();
    for size in [8, 32, 128] {
        let memory = SymbolicMemory::new();
        // The theorem frontend represents these pointers in one block, so
        // unrelated ranges remain candidates for the adjacency search.
        let pointer = |index| {
            Address::new(
                AddressBase::ExternalArgument,
                crate::kernel::test_terms::scale_int32(term(index), 4),
            )
        };
        let source = Proposition::MemoryLoadable {
            point: Default::default(),
            memory: memory.clone(),
            base: pointer(1),
            bytes: 16.into(),
            wide: false,
        };
        let mut context = PureFactContext::new();
        for index in 0..size {
            context = context.assume_proposition(Proposition::MemoryLoadable {
                point: Default::default(),
                memory: memory.clone(),
                base: pointer(100 + index),
                bytes: 16.into(),
                wide: false,
            });
            context = context.assume_condition_field(
                crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::LessThan,
                    [
                        crate::kernel::MachineOperandView::Old(&word(10_000 + index)),
                        crate::kernel::MachineOperandView::Old(&1000.into()),
                    ],
                ),
                true,
            );
        }
        context = context.assume_proposition(source.clone());
        let goal = Proposition::MemoryLoadable {
            point: Default::default(),
            memory,
            base: pointer(1).offset_by_bytes(4),
            bytes: 4.into(),
            wide: false,
        };
        let (proof, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::search::ProofSearch::derive_solve_atomic_proposition(&(context), &goal)
                .unwrap()
        });
        assert_eq!(proof.context_premises(), vec![source]);
        samples.push(work);
    }
    assert!(
        samples[2].saturating_sub(samples[1]) <= 5 * samples[1].saturating_sub(samples[0]) + 64,
        "covering loadability must scale linearly: {samples:?}"
    );
    eprintln!("covering loadability work: {samples:?}");
}

#[test]
fn arithmetic_candidates_omit_registered_read_definitions() {
    let mut samples = Vec::new();
    for size in [4, 16, 64] {
        let memory = intern_memory(SymbolicMemory::new().with_block("buffer", 4096));
        let mut context = PureFactContext::new();
        let mut reads = Vec::new();
        for index in 0..size {
            let read = OldMachineTerm::read_named(
                ProgramPoint::at(&memory),
                Box::new(Address::new(
                    "buffer".into(),
                    AddressOffset::constant(index * 4),
                )),
                LoadKind::Int32,
            );
            let (variable, load) = load_variable_for_term(&read).unwrap();
            context = context.assume_condition_field(
                crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    [
                        crate::kernel::MachineOperandView::Old(&OldMachineTerm::var(variable)),
                        crate::kernel::MachineOperandView::Old(&load),
                    ],
                ),
                true,
            );
            reads.push((variable, load));
        }
        // An equation between different reads is useful, even when its left
        // operand is a reserved load name. It must remain a candidate.
        let alias = Proposition::condition_is(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    crate::kernel::MachineOperandView::Old(&OldMachineTerm::var(reads[0].0)),
                    crate::kernel::MachineOperandView::Old(&reads[1].1.clone()),
                ],
            ),
            true,
        );
        context = context.assume_proposition(alias.clone());
        let sum = reads.iter().fold(0.into(), |sum, (variable, _)| {
            binary_node!(Int32, Add, sum, OldMachineTerm::var(*variable),)
        });
        let goal = Proposition::condition_is(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    crate::kernel::MachineOperandView::Old(&sum),
                    crate::kernel::MachineOperandView::Old(&7.into()),
                ],
            ),
            true,
        );
        let ((equalities, premises), work) =
            crate::instrumentation::measure_deterministic_work(|| {
                (
                    connected_equalities(&context, &goal).unwrap(),
                    arithmetic_connected_premises(&context, &goal).unwrap(),
                )
            });
        assert_eq!(equalities, vec![alias.clone()]);
        assert_eq!(premises, vec![alias]);
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= 5 * pair[0]),
        "{samples:?}"
    );
    eprintln!("registered read candidate work: {samples:?}");
}

/// Ordering the connected premises by admission reads each selected fact's
/// ordinal once: the work grows with the chain the goal reaches, and not
/// with unrelated facts admitted before or after it.
#[test]
fn connected_premises_in_admission_order_cost_what_the_chain_costs() {
    let le = |left: u64, right: u64| {
        Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual.condition(
                IntegerTerm::var(Variable(left)),
                IntegerTerm::var(Variable(right)),
            ),
            true,
        )
    };
    let selection_work = |chain: u64, unrelated: u64| {
        let base = 796_000 + chain * 10_000 + unrelated * 3;
        let mut context = PureFactContext::new();
        for index in 0..unrelated {
            context =
                context.assume_proposition(le(base + 5_000 + 2 * index, base + 5_001 + 2 * index));
        }
        let facts = (0..chain)
            .map(|index| le(base + index, base + index + 1))
            .collect::<Vec<_>>();
        // Admit the chain from its far end, so admission order and the
        // chain's own order differ.
        for fact in facts.iter().rev() {
            context = context.assume_proposition(fact.clone());
        }
        let goal = le(base, base + chain);
        let (premises, work) = crate::instrumentation::measure_deterministic_work(|| {
            arithmetic_connected_premises(&context, &goal).unwrap()
        });
        assert_eq!(premises, facts.iter().rev().cloned().collect::<Vec<_>>());
        work
    };
    let by_chain = [8, 16, 32, 64].map(|chain| selection_work(chain, 64));
    assert!(
        by_chain.windows(2).all(|pair| pair[1] <= 3 * pair[0]),
        "work as the chain doubles: {by_chain:?}"
    );
    let by_unrelated = [64, 128, 256, 512].map(|unrelated| selection_work(16, unrelated));
    assert!(
        by_unrelated
            .windows(2)
            .all(|pair| pair[1] <= pair[0] + pair[0] / 4),
        "work as unrelated facts double: {by_unrelated:?}"
    );
    eprintln!("admission-ordered selection work: {by_chain:?} {by_unrelated:?}");
}
