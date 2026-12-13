// Scaling tests of `src/surface/proof/selected_arithmetic.rs`: deterministic
// work and proof construction measured at several input sizes.

use super::*;
use crate::kernel::test_terms::{
    int32_literal, int32_value, int32_var, retained_int32, root_condition,
};
use crate::kernel::{CompareRelation, MachineIntegerType};
use crate::surface::proof::pure_theorems::PureTheoremContext;
use crate::surface::tests::raw_machine_comparison;

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.0s in the parallel gate"]
fn failed_integer_bridge_does_not_construct_unused_facts() {
    let mut samples = Vec::new();
    for size in [4, 16, 64] {
        let value = int32_var(Variable(910_001));
        let written = SyntaxTerm::ProgramExpression(ProgramExpression::Variable("x".into()));
        let mut facts = Vec::new();
        let mut surfaces = SurfacePropositionMap::default();
        for index in 0..size {
            let fact = Proposition::condition_is(
                root_condition::written_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::LessThan,
                    [&value, &int32_literal(100 + index)],
                ),
                true,
            );
            let surface = relate(
                written.clone(),
                SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(100 + index))),
                Relation::Less,
            );
            surfaces.record_lowering(&surface, &fact).unwrap();
            facts.push(fact);
        }
        let context = PureTheoremContext {
            diagnostic_names: Default::default(),
            declaration_bindings: BTreeMap::new(),
            let_definitions: Vec::new(),
            integer_values: PersistentBinderMap::default(),
            point: crate::kernel::ProgramPoint::starting_at(&SymbolicMemory::new()),
            values: ProgramValueBindings::from([("x".into(), int32_value(value))]),
            array_refs: BTreeMap::new(),
            requires: facts.clone(),
            surface_requirements: surfaces,
            native_parameter_types: Default::default(),
        };
        let predicates = PredicateEnvironment::new(&[]);
        let functions = ClickFunctionEnvironment::new(&[]);
        let theorems = TheoremEnvironment::with_standard_library(&[]).unwrap();
        let definitions = SpecDefinitions::new(&predicates, &functions);
        // `to_integer(x) + 1` is Integer arithmetic, so the goals stay Integer
        // claims: `to_integer(x) <= -1` alone would be the native `x <= -1`,
        // which plain selected-premise arithmetic decides with no bridge.
        let successor = SyntaxTerm::Add(
            Box::new(to_integer(&written)),
            Box::new(integer_literal("1")),
        );
        let surface_goal = relate(successor.clone(), integer_literal("0"), Relation::LessEqual);
        let lowering = Proof::for_pure_goal(
            crate::surface::ClaimId::test("unprovable bridge"),
            &facts,
            Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(true), true),
            &context,
            definitions,
            &theorems,
        );
        let goal = lowering
            .lower_surface_proposition(&surface_goal, "test goal")
            .unwrap();
        let proof = Proof::for_pure_surface_goal(
            crate::surface::ClaimId::test("unprovable bridge"),
            &facts,
            goal,
            surface_goal,
            &context,
            definitions,
            &theorems,
        );
        let before = BRIDGE_ESTABLISHMENTS.with(std::cell::Cell::get);
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::search::ProofSearch::try_bridged_selected_arithmetic(&(proof))
        });
        assert!(
            result.unwrap().is_none(),
            "upper bounds do not imply x + 1 <= 0"
        );
        let constructions = BRIDGE_ESTABLISHMENTS.with(std::cell::Cell::get) - before;
        assert_eq!(
            constructions, 0,
            "an unprovable goal must not construct bridge facts"
        );
        let positive_surface = relate(successor, integer_literal("100"), Relation::LessEqual);
        let positive_goal = lowering
            .lower_surface_proposition(&positive_surface, "positive bridge goal")
            .unwrap();
        let positive = Proof::for_pure_surface_goal(
            crate::surface::ClaimId::test("one selected bridge"),
            &facts,
            positive_goal,
            positive_surface,
            &context,
            definitions,
            &theorems,
        );
        let before = BRIDGE_ESTABLISHMENTS.with(std::cell::Cell::get);
        let closed =
            crate::kernel::search::ProofSearch::try_bridged_selected_arithmetic(&(positive))
                .unwrap()
                .expect("the bound x < 100 proves x + 1 <= 100");
        assert!(closed.is_complete());
        // Selected-premise arithmetic reads the native bound `x < 100` as its Integer reading,
        // the same fact in its one form, so no carrying bridge is built.
        assert_eq!(
            BRIDGE_ESTABLISHMENTS.with(std::cell::Cell::get) - before,
            0,
            "a native bound needs no constructed bridge"
        );
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= 5 * pair[0]),
        "{samples:?}"
    );
    eprintln!("unprovable integer bridge work: {samples:?}");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.9s in the parallel gate"]
fn disequality_refutation_work_ignores_unrelated_facts() {
    let mut samples = Vec::new();
    for size in [4, 16, 64] {
        let (k, j, y) = (
            int32_var(Variable(911_001)),
            int32_var(Variable(911_002)),
            int32_var(Variable(911_003)),
        );
        let written =
            |name: &str| SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.into()));
        let mut surfaces = SurfacePropositionMap::default();
        let order = Proposition::condition_is(
            root_condition::written_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                [&k, &j],
            ),
            true,
        );
        surfaces
            .record_lowering(&relate(written("k"), written("j"), Relation::Less), &order)
            .unwrap();
        let mut facts = vec![order];
        // Bounds on an unrelated value, which the refutation of `k == j`
        // never reads.
        for index in 0..size {
            let fact = Proposition::condition_is(
                root_condition::written_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::LessThan,
                    [&y, &int32_literal(100 + index)],
                ),
                true,
            );
            let surface = relate(
                written("y"),
                SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(100 + index))),
                Relation::Less,
            );
            surfaces.record_lowering(&surface, &fact).unwrap();
            facts.push(fact);
        }
        let context = PureTheoremContext {
            diagnostic_names: Default::default(),
            declaration_bindings: BTreeMap::new(),
            let_definitions: Vec::new(),
            integer_values: PersistentBinderMap::default(),
            point: crate::kernel::ProgramPoint::starting_at(&SymbolicMemory::new()),
            values: ProgramValueBindings::from([
                ("k".into(), int32_value(k)),
                ("j".into(), int32_value(j)),
                ("y".into(), int32_value(y)),
            ]),
            array_refs: BTreeMap::new(),
            requires: facts.clone(),
            surface_requirements: surfaces,
            native_parameter_types: Default::default(),
        };
        let predicates = PredicateEnvironment::new(&[]);
        let functions = ClickFunctionEnvironment::new(&[]);
        let theorems = TheoremEnvironment::with_standard_library(&[]).unwrap();
        let definitions = SpecDefinitions::new(&predicates, &functions);
        let surface_goal = SyntaxProposition::Comparison {
            left: written("k"),
            operator: ComparisonOperator::NotEqual,
            right: written("j"),
        };
        let lowering = Proof::for_pure_goal(
            crate::surface::ClaimId::test("disequality"),
            &facts,
            Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(true), true),
            &context,
            definitions,
            &theorems,
        );
        let goal = lowering
            .lower_surface_proposition(&surface_goal, "test goal")
            .unwrap();
        let proof = Proof::for_pure_surface_goal(
            crate::surface::ClaimId::test("disequality"),
            &facts,
            goal,
            surface_goal,
            &context,
            definitions,
            &theorems,
        );
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::search::ProofSearch::try_disequality_by_selected_refutation(&(proof))
        });
        let closed = result.unwrap().expect("k < j refutes k == j, so k != j");
        assert!(closed.is_complete());
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= 2 * pair[0]),
        "{samples:?}"
    );
    eprintln!("disequality refutation work: {samples:?}");
}

#[test]
fn retained_machine_rewrite_admission_reads_only_comparison_roots() {
    use crate::kernel::{
        IntegerTerm, KernelTerm, KernelTermExport, KernelTermImport, MachineBinaryOp,
        SharedMachineIntegerTerm,
    };
    for format in [
        MachineIntegerType::Int32,
        MachineIntegerType::UInt64,
        MachineIntegerType::Int128,
    ] {
        let mut previous = None;
        for size in [16, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let mut root = int32_var(Variable(995454)).with_machine_observation_type(format);
            let leaf = root.clone();
            for _ in 0..size {
                root = KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Add,
                    [root, leaf.clone()],
                );
            }
            let side = |root| {
                IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(format, root).unwrap())
                    .into()
            };
            let proposition = Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::Equal.written(side(root), side(leaf)),
                true,
            );
            let exports = KernelTermExport::machine_export_count();
            let (accepted, work) = crate::instrumentation::measure_deterministic_work(|| {
                is_rewrite_equality(&proposition)
            });
            assert_eq!(accepted, format.format().bits() <= 64);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            if let Some(before) = previous {
                assert_eq!(work, before);
            }
            previous = Some(work);
        }
    }
}

#[test]
fn rewrite_history_keys_share_call_carriers_and_keep_state_authority() {
    use super::search::RewriteGoalKey;
    use crate::kernel::{
        KernelTermImport, Pointer, PureFunctionArgument, SharedMachineIntegerTerm,
        SharedPureApplication,
    };
    let mut samples = Vec::new();
    for depth in [4, 16, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::symbolic(Variable(995941));
        let before = SymbolicMemory::new();
        let after = before.clone().store(
            pointer.clone(),
            ProgramValue::Int32(retained_int32(int32_literal(7))),
        );
        let goal = |memory, format| {
            let application = SharedPureApplication::intern_fixture(
                "read_length".into(),
                vec![PureFunctionArgument::ArrayRef {
                    point: Some(crate::kernel::ProgramPoint::of_memory(&memory)),
                    pointer: ProgramValue::Pointer(Pointer::new(
                        pointer.clone(),
                        ProgramType::Int32Pointer,
                    )),
                    element_type: ProgramType::Int32,
                }],
            );
            let mut root = KernelTermImport::default().machine_call(format, &application);
            for _ in 0..depth {
                let application = SharedPureApplication::intern_fixture(
                    "nested_length".into(),
                    vec![PureFunctionArgument::SharedMachine(
                        SharedMachineIntegerTerm::from_shared(format, root).unwrap(),
                    )],
                );
                root = KernelTermImport::default().machine_call(format, &application);
            }
            Proposition::condition_is(
                raw_machine_comparison(
                    format,
                    CompareRelation::Equal,
                    root.machine_conversion_leaf().unwrap(),
                    &crate::kernel::machine_integer::range::constant_word(format, &0.into())
                        .unwrap(),
                ),
                true,
            )
        };
        let a = goal(before.clone(), MachineIntegerType::UInt64);
        let b = goal(before.clone(), MachineIntegerType::UInt64);
        // Fresh carriers of one read at one state are one goal.
        assert_eq!(a, b, "one goal despite fresh producer handles");
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        let ((ka, kb), work) = crate::instrumentation::measure_deterministic_work(|| {
            (RewriteGoalKey::new(&a), RewriteGoalKey::new(&b))
        });
        assert!(matches!(ka, RewriteGoalKey::Identity(_)));
        assert_eq!(ka, kb, "one rewrite goal despite fresh carriers");
        assert_ne!(
            ka,
            RewriteGoalKey::new(&goal(after, MachineIntegerType::UInt64))
        );
        assert_ne!(
            ka,
            RewriteGoalKey::new(&goal(before, MachineIntegerType::Int64))
        );
        let mut negated = b;
        let Proposition::ConditionIs(_, wanted) = &mut negated else {
            unreachable!()
        };
        *wanted = false;
        assert_ne!(ka, RewriteGoalKey::new(&negated));
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
        samples.push(work);
    }
    assert!(
        samples[0] > 0 && samples[1] <= 5 * samples[0] && samples[2] <= 5 * samples[1],
        "{samples:?}"
    );
}

/// A false claim `(x & 1u64) == 0u64` beside `x == (p | 1u64)`, `related`
/// equalities `y == x` connected to it, and `unrelated` equalities on other
/// values. Rewriting `x` by `p | 1u64` gives a goal that computes false.
/// Returns the work of the refusal, and its message.
#[cfg(not(feature = "fast-gate"))]
fn refuted_rewrite_chain_work(related: usize, unrelated: usize) -> (usize, String) {
    let (result, work) = rewrite_chain_theorem_work(related, unrelated, "(x & 1u64) == 0u64");
    (work, result.expect_err("the claim is false"))
}

/// The work of verifying `ensures claim;` beside the facts that
/// `refuted_rewrite_chain_work` states.
#[cfg(not(feature = "fast-gate"))]
fn rewrite_chain_theorem_work(
    related: usize,
    unrelated: usize,
    claim: &str,
) -> (Result<(), String>, usize) {
    let parameters = (0..related)
        .map(|index| format!(", y{index}: uint64"))
        .chain((0..unrelated).map(|index| format!(", z{index}: uint64")))
        .collect::<String>();
    let requirements = (0..related)
        .map(|index| format!("requires y{index} == x; "))
        .chain((0..unrelated).map(|index| format!("requires z{index} == q; ")))
        .collect::<String>();
    let source = format!(
        "theorem wrong_low_bit(x: uint64, p: uint64, q: uint64{parameters}) {{ \
         requires x == (p | 1u64); requires (x & 1u64) == 1u64; {requirements}\
         ensures {claim}; }}"
    );
    let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
        crate::surface::verify_c_sources(&source, &[])
    });
    (result.map(|_| ()).map_err(|error| error.to_string()), work)
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: refused claims beside growing connected equalities take 1.1s"]
fn connected_rewrite_chain_stops_at_a_rewrite_that_computes_false() {
    // The first call pays one-time setup.
    refuted_rewrite_chain_work(0, 0);
    let sizes = [4, 16, 32];
    let samples = sizes.map(|related| refuted_rewrite_chain_work(related, 0));
    for (sample, _) in samples.iter().zip(sizes) {
        assert!(
            !sample.1.contains("budget"),
            "the refusal must not exhaust a budget: {}",
            sample.1
        );
    }
    for (pair, size) in samples.windows(2).zip(sizes.windows(2)) {
        // Linear in the connected equalities: once a rewrite computes
        // false, the search stops instead of trying every short chain.
        assert!(
            pair[1].0 * size[0] <= pair[0].0 * size[1],
            "the chain kept searching a refuted goal: {:?}",
            samples.each_ref().map(|sample| sample.0)
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: refused and proved claims beside growing unrelated equalities take 1.2s"]
fn connected_rewrite_chain_refutation_ignores_unrelated_equalities() {
    refuted_rewrite_chain_work(0, 0);
    // Stating more facts costs the same with any claim; subtract the work of
    // the same theorem with a claim that closes directly.
    let samples = [0, 16, 64].map(|unrelated| {
        let (stated, baseline) = rewrite_chain_theorem_work(4, unrelated, "x == x");
        stated.expect("the claim holds");
        refuted_rewrite_chain_work(4, unrelated)
            .0
            .saturating_sub(baseline)
    });
    assert!(
        samples
            .iter()
            .all(|work| *work <= samples[0] + samples[0] / 4),
        "the refusal read unrelated equalities: {samples:?}"
    );
}

/// Verify `ensures claim;` beside `related` equalities `y == x` connected to
/// it and `bounds` facts `x != c` that each decision of a rewritten goal
/// reads. Returns the result, the work, and how many rewritten goals the
/// connected chain searches decided as `close()` does, per search entered.
#[cfg(not(feature = "fast-gate"))]
fn undecided_rewrite_chain(
    related: usize,
    bounds: usize,
    claim: &str,
) -> (Result<(), String>, usize, usize, usize) {
    let parameters = (0..related)
        .map(|index| format!(", y{index}: uint64"))
        .collect::<String>();
    let requirements = (0..bounds)
        .map(|index| format!("requires x != {}u64; ", 1000 + index))
        .chain((0..related).map(|index| format!("requires y{index} == x; ")))
        .collect::<String>();
    let source = format!(
        "theorem undecided(x: uint64, p: uint64{parameters}) {{ \
         requires x == (p | 1u64); {requirements}ensures {claim}; }}"
    );
    let decisions = CHAIN_SOLVE_DECISIONS.with(std::cell::Cell::get);
    let searches = CHAIN_SEARCHES.with(std::cell::Cell::get);
    let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
        crate::surface::verify_c_sources(&source, &[])
    });
    (
        result.map(|_| ()).map_err(|error| error.to_string()),
        work,
        CHAIN_SOLVE_DECISIONS.with(std::cell::Cell::get) - decisions,
        CHAIN_SEARCHES.with(std::cell::Cell::get) - searches,
    )
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: undecided claims beside 8 to 64 connected equalities take 6.5s"]
fn connected_rewrite_chain_solve_decisions_stay_within_their_allowance() {
    undecided_rewrite_chain(0, 0, "x == x").0.unwrap();
    let sizes = [8, 16, 32, 64];
    let samples = sizes.map(|related| undecided_rewrite_chain(related, 0, "x <= 5u64"));
    for (result, _, decisions, searches) in &samples {
        result.as_ref().expect_err("x <= 5 does not follow");
        assert!(
            *decisions <= REWRITE_SOLVE_CLOSURES * *searches,
            "solve decisions escaped the allowance: {decisions} in {searches} searches"
        );
    }
    // Once the allowance binds, a larger component decides no more goals.
    assert!(
        samples
            .iter()
            .all(|sample| (sample.2, sample.3) == (samples[0].2, samples[0].3)),
        "{:?}",
        samples.each_ref().map(|sample| (sample.2, sample.3))
    );
    let work = samples.each_ref().map(|sample| sample.1);
    for (pair, size) in work.windows(2).zip(sizes.windows(2)) {
        assert!(
            pair[1] * size[0] <= 2 * pair[0] * size[1],
            "chain work grew faster than the component: {work:?}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: undecided claims beside growing bounds take 4.4s"]
fn connected_rewrite_chain_decides_a_bounded_number_of_larger_goals() {
    undecided_rewrite_chain(0, 0, "x == x").0.unwrap();
    let sizes = [4, 16, 64];
    let samples = sizes.map(|bounds| undecided_rewrite_chain(32, bounds, "x <= 5u64"));
    for (result, _, decisions, searches) in &samples {
        result.as_ref().expect_err("x <= 5 does not follow");
        assert!(*decisions <= REWRITE_SOLVE_CLOSURES * *searches);
    }
    // The facts each decision reads do not buy more decisions.
    assert!(
        samples.iter().all(|sample| sample.2 == samples[0].2),
        "{:?}",
        samples.each_ref().map(|sample| sample.2)
    );
    let work = samples.each_ref().map(|sample| sample.1);
    for (pair, size) in work.windows(2).zip(sizes.windows(2)) {
        assert!(
            pair[1] * size[0] <= 2 * pair[0] * size[1],
            "decision work grew faster than the facts it reads: {work:?}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: two rewrite-chain proofs take 0.7s"]
fn connected_rewrite_chain_still_closes_a_goal_one_rewrite_away() {
    for related in [8, 64] {
        let (result, ..) = undecided_rewrite_chain(related, 0, "(y5 & 1u64) == 1u64");
        result.expect("rewriting y5 by x and x by p | 1u64 proves the low bit");
    }
}

/// Verifies the undecided `ensures x <= u;` beside `related` aliases
/// `a == x` and `b == u` of each side, with the seen-goal skip on or off.
/// Rewriting the two sides commutes, so the chain reaches each goal by
/// more than one order. Returns the goals the chain explored, in order, the
/// checked rewrite steps it applied, the steps whose goal the applicability
/// scan mispredicted, and the work.
#[cfg(not(feature = "fast-gate"))]
fn explored_rewrite_chain(
    related: usize,
    skip: bool,
) -> (Vec<(search::RewriteGoalKey, usize)>, usize, usize, usize) {
    let parameters = (0..related)
        .map(|index| format!(", a{index}: int32, b{index}: int32"))
        .collect::<String>();
    let requirements = (0..related)
        .map(|index| format!("requires a{index} == x; requires b{index} == u; "))
        .collect::<String>();
    let source = format!(
        "theorem commuting(x: int32, u: int32{parameters}) {{ {requirements}ensures x <= u; }}"
    );
    CHAIN_SEEN_SKIP_DISABLED.with(|disabled| disabled.set(!skip));
    CHAIN_EXPLORED.with(|explored| explored.borrow_mut().clear());
    let steps = CHAIN_REWRITE_STEPS.with(std::cell::Cell::get);
    let misses = CHAIN_PREDICTION_MISSES.with(std::cell::Cell::get);
    let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
        crate::surface::verify_c_sources(&source, &[])
    });
    CHAIN_SEEN_SKIP_DISABLED.with(|disabled| disabled.set(false));
    result.expect_err("x <= u does not follow");
    (
        CHAIN_EXPLORED.with(|explored| explored.take()),
        CHAIN_REWRITE_STEPS.with(std::cell::Cell::get) - steps,
        CHAIN_PREDICTION_MISSES.with(std::cell::Cell::get) - misses,
        work,
    )
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: four undecided rewrite-chain claims take 3s"]
fn connected_rewrite_chain_skips_explored_goals_without_changing_them() {
    undecided_rewrite_chain(0, 0, "x == x").0.unwrap();
    for related in [2, 4] {
        let (explored, steps, misses, work) = explored_rewrite_chain(related, true);
        let (unskipped, all_steps, all_misses, all_work) = explored_rewrite_chain(related, false);
        assert!(!explored.is_empty());
        assert_eq!(misses + all_misses, 0, "the scan predicts each step's goal");
        assert_eq!(explored, unskipped, "the skip changed the explored goals");
        assert!(
            steps < all_steps,
            "explored goals were rewritten again: {steps} of {all_steps} steps"
        );
        assert!(work < all_work, "{work} of {all_work} units");
        eprintln!("related {related}: {steps} of {all_steps} steps, {work} of {all_work} units");
    }
}
