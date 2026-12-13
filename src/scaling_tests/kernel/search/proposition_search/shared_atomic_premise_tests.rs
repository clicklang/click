// Scaling tests of `src/kernel/search/proposition_search.rs` (module `shared_atomic_premise_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::{CompareRelation, MachineIntegerType};

#[test]
fn solve_retains_recorded_equality_edges_instead_of_connected_aliases() {
    let mut samples = Vec::new();
    for count in [8, 16, 32, 64, 128] {
        let term = |index| OldMachineTerm::var(Variable(9_320_000 + index));
        let equality = |left, right| {
            Proposition::condition_is(
                crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    [
                        crate::kernel::MachineOperandView::Old(&term(left)),
                        crate::kernel::MachineOperandView::Old(&term(right)),
                    ],
                ),
                true,
            )
        };
        let first = equality(0, 1);
        let second = equality(1, 2);
        let goal = equality(0, 2);
        let mut context = PureFactContext::new()
            .assume_proposition(first.clone())
            .assume_proposition(second.clone());
        for index in 2..count {
            context = context.assume_proposition(equality(1, 10 + index as u64));
        }
        let (derivation, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::search::ProofSearch::derive_solve_proposition(&(context), &goal).unwrap()
        });
        let premises = derivation.context_premises();
        assert_eq!(premises.len(), 2, "count {count}");
        assert!(premises.contains(&first) && premises.contains(&second));
        assert!(derivation.check(&context));
        for remaining in [first, second] {
            let partial = PureFactContext::new().assume_proposition(remaining);
            assert!(!derivation.check(&partial));
        }
        samples.push((count, work));
    }
    for pair in samples.windows(2) {
        assert!(pair[1].1 <= pair[0].1.saturating_mul(3), "{samples:?}");
    }
}

// Connected pointer aliases used to make solve spell every historical
// premise even though the checked equality uses just these two links.
#[test]
fn solve_reduces_connected_pointer_premises_before_spelling() {
    let mut samples = Vec::new();
    for count in [8, 16, 32, 64, 128] {
        let pointer = |index| Address::symbolic(Variable(index));
        let left = pointer(1);
        let middle = pointer(2);
        let right = pointer(3);
        let equality = |left, right| {
            Proposition::condition_is(StoredConditionTerm::address_equal(&left, &right), true)
        };
        let first = equality(left.clone(), middle.clone());
        let second = equality(middle.clone(), right.clone());
        let goal = equality(left, right);
        let mut context = PureFactContext::new()
            .assume_proposition(first.clone())
            .assume_proposition(second.clone());
        for index in 2..count {
            context =
                context.assume_proposition(equality(middle.clone(), pointer(10 + index as u64)));
        }
        let (evidence, id) = context
            .selected_for_test()
            .proves_atomic_for_derivation_with_id(&goal, true);
        let evidence = evidence.expect("the alias chain proves the goal");
        let (selected, work) = crate::instrumentation::measure_deterministic_work(|| {
            reduce_solve_atomic_premises(&goal, true, (context, id, evidence)).unwrap()
        });
        let (reduced, id, evidence) = selected;
        let premises = RetainedPremises::from_context(&reduced);
        assert_eq!(premises.named().len(), 2);
        assert!(premises.named().contains(&first));
        assert!(premises.named().contains(&second));
        let derivation = proposition_derivation(
            &goal,
            PropositionDerivationRule::ContextualAtomic {
                premises,
                premises_id: id,
                extended_rules: true,
                evidence,
            },
        );
        assert!(derivation.check(&reduced));
        // Neither required link can be supplied by the discarded aliases.
        for remaining in [first, second] {
            let partial = PureFactContext::new().assume_proposition(remaining);
            assert!(!derivation.check(&partial));
        }
        samples.push((count, work));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1.saturating_mul(3),
            "bounded premise reduction grew too quickly: {samples:?}"
        );
    }
}

#[test]
fn solve_retains_recorded_load_address_equality_premises() {
    let mut samples = Vec::new();
    for count in [8u64, 16, 32, 64, 128] {
        let term = |index: u64| OldMachineTerm::var(Variable(9_330_000 + index));
        let memory = intern_memory(SymbolicMemory::new().with_block("indexed", 8));
        let load = |offset| {
            crate::kernel::canonical_term(&OldMachineTerm::read_named(
                ProgramPoint::at(&memory),
                Box::new(Address::new("indexed".into(), offset)),
                LoadKind::Int32,
            ))
        };
        let indexed = load(AddressOffset::scaled_int32_node(term(0), 4));
        let first = load(AddressOffset::constant(0));
        let equality = |left, right| {
            Proposition::condition_is(
                crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    [
                        crate::kernel::MachineOperandView::Old(&left),
                        crate::kernel::MachineOperandView::Old(&right),
                    ],
                ),
                true,
            )
        };
        let required = equality(term(0), OldMachineTerm::constant(0));
        let mut context = PureFactContext::new().assume_proposition(required.clone());
        for index in 1..count {
            context = context.assume_proposition(equality(term(0), term(index)));
        }
        let goal = equality(indexed, first);
        let (derivation, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::search::ProofSearch::derive_solve_proposition(&(context), &goal).unwrap()
        });
        assert_eq!(derivation.context_premises(), vec![required.clone()]);
        assert!(derivation.check(&context));
        assert!(!derivation.check(&PureFactContext::new()));
        samples.push((count, work));
    }
    for pair in samples.windows(2) {
        assert!(pair[1].1 <= pair[0].1.saturating_mul(3), "{samples:?}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn native_view_prefix_retains_only_its_order_path() {
    let mut samples = Vec::new();
    for count in [32, 64, 128, 256] {
        let n = OldMachineTerm::var(Variable(9_340_000));
        let middle = OldMachineTerm::var(Variable(9_340_001));
        let le = |left, right| {
            Proposition::condition_is(StoredConditionTerm::uint64_less_equal(left, right), true)
        };
        let first = le(OldMachineTerm::uint64_constant(1), middle.clone());
        let second = le(middle, n.clone());
        let memory = SymbolicMemory::new();
        let base = Address::symbolic(Variable(9_340_002));
        let source = Proposition::MemoryLoadable {
            point: Default::default(),
            memory: memory.clone(),
            base: base.clone(),
            bytes: crate::kernel::StoredMachineTerm::from_written_word(
                crate::kernel::MachineIntegerType::UInt64,
                n.clone(),
            ),
            wide: true,
        };
        let goal = Proposition::MemoryLoadable {
            point: Default::default(),
            memory,
            base,
            bytes: crate::kernel::StoredMachineTerm::from_written_word(
                crate::kernel::MachineIntegerType::UInt64,
                OldMachineTerm::uint64_constant(1),
            ),
            wide: true,
        };
        let mut context = PureFactContext::new()
            .assume_proposition(source.clone())
            .assume_proposition(first.clone())
            .assume_proposition(second.clone());
        for bound in 2..2 + count {
            context =
                context.assume_proposition(le(n.clone(), OldMachineTerm::uint64_constant(bound)));
        }
        let (derivation, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::search::ProofSearch::derive_solve_atomic_proposition(&(context), &goal)
                .unwrap()
        });
        let premises = derivation.context_premises();
        assert_eq!(premises.len(), 3);
        let required = [&source, &first, &second];
        for missing in required {
            assert!(premises.contains(missing));
            let without = required
                .into_iter()
                .filter(|premise| *premise != missing)
                .cloned()
                .fold(PureFactContext::new(), PureFactContext::assume_proposition);
            assert!(!derivation.check(&without));
        }
        assert!(derivation.check(&context));
        samples.push((count, work));
    }
    for pair in samples.windows(2) {
        assert!(pair[1].1 <= pair[0].1.saturating_mul(3), "{samples:?}");
    }
}

#[test]
fn solve_retains_common_base_pointer_equality_for_load_congruence() {
    let mut samples = Vec::new();
    for count in [8u64, 16, 32, 64, 128] {
        let pointer = |index| {
            Address::new(
                "indexed".into(),
                AddressOffset::scaled_int32_node(
                    OldMachineTerm::var(Variable(9_340_000 + index)),
                    4,
                ),
            )
        };
        let equality = |left, right| {
            Proposition::condition_is(StoredConditionTerm::address_equal(&left, &right), true)
        };
        let required = equality(pointer(0), pointer(1));
        let mut context = PureFactContext::new().assume_proposition(required.clone());
        for index in 2..count {
            context = context.assume_proposition(equality(pointer(0), pointer(index)));
        }
        let memory = intern_memory(SymbolicMemory::new().with_block("indexed", 4096));
        let load = |index| {
            let mut at = pointer(index);
            at.set_offset(AddressOffset::raw_add(
                at.offset.clone(),
                AddressOffset::constant(4),
            ));
            crate::kernel::canonical_term(&OldMachineTerm::read_named(
                ProgramPoint::at(&memory),
                Box::new(at),
                LoadKind::Int32,
            ))
        };
        let goal = Proposition::condition_is(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    crate::kernel::MachineOperandView::Old(&load(0)),
                    crate::kernel::MachineOperandView::Old(&load(1)),
                ],
            ),
            true,
        );
        let (derivation, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::search::ProofSearch::derive_solve_proposition(&(context), &goal).unwrap()
        });
        assert_eq!(derivation.context_premises(), vec![required.clone()]);
        assert!(derivation.check(&context));
        assert!(!derivation.check(&PureFactContext::new()));
        samples.push((count, work));
    }
    for pair in samples.windows(2) {
        assert!(pair[1].1 <= pair[0].1.saturating_mul(3), "{samples:?}");
    }
    assert!(samples.last().unwrap().1 < 4096, "{samples:?}");
}
