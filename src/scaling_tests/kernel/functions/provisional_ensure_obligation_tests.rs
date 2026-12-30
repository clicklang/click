// Scaling tests of `src/kernel/functions.rs` (module `provisional_ensure_obligation_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::test_terms as roots;

#[test]
fn return_checks_share_facts_but_keep_instance_obligations_private() {
    use crate::kernel::execution_facts::take_fact_reads;
    let named = |name: &str| Proposition::Predicate {
        name: name.to_owned(),
        arguments: vec![],
    };
    let obligations = [
        ProofObligation::new(named("private")),
        ProofObligation::verification_condition(named("owed")),
    ];
    let mut work = Vec::new();
    for size in [1, 8, 64, 512] {
        let mut base = PureFactContext::new();
        let mut facts = ExecutionFacts::new();
        for index in 0..size {
            base = base.assume_proposition(named(&format!("base{index}")));
            facts.push(ExecutionPureFact::certified(named(&format!(
                "prefix{index}"
            ))));
        }
        take_fact_reads();
        let prefix = ReturnFactPrefix::new(&base, &facts);
        let private = prefix.for_instance_bodies(&obligations);
        assert_eq!(take_fact_reads(), size);
        assert!(private.contains_proposition_fact(&named("private")));
        assert!(!private.contains_proposition_fact(&named("owed")));
        assert!(private.contains_proposition_fact(&named("prefix0")));
        facts.push(ExecutionPureFact::certified(named("body")));
        facts.push(ExecutionPureFact::certified(named("additional")));
        take_fact_reads();
        let (returned, units) =
            crate::instrumentation::measure_deterministic_work(|| prefix.finish(&facts));
        work.push(units);
        assert_eq!(take_fact_reads(), 2, "only the new facts at size {size}");
        assert!(!returned.contains_proposition_fact(&named("private")));
        assert!(!returned.contains_proposition_fact(&named("owed")));
        assert!(!private.contains_proposition_fact(&named("body")));
        assert!(!base.contains_proposition_fact(&named("prefix0")));
        for name in ["base0", "prefix0", "body", "additional"] {
            assert!(returned.contains_proposition_fact(&named(name)));
        }
    }
    assert!(work.iter().all(|&n| n <= 2 * work[0] + 16), "{work:?}");
}

#[test]
fn provisional_ensure_loadability_work_ignores_unrelated_facts() {
    let memory = SymbolicMemory::new();
    let data = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
    let state = ExecutionState::new()
        .with_local("data", ProgramValue::pointer(data.clone()))
        .with_memory(memory.clone());
    let ensure = SpecProposition::Comparison {
        left: SpecExpression::MemoryLoad {
            point: SpecPoint::Current,
            pointer: Box::new(SpecExpression::PointerOffset {
                pointer: Box::new(SpecExpression::ProgramExpression(
                    crate::kernel::program_expression::variable("data"),
                )),
                elements: Box::new(SpecExpression::ProgramExpression(
                    crate::kernel::program_expression::int32_literal(1),
                )),
                byte_width: 4,
            }),
            value_type: ProgramType::Int32,
            exact: false,
        },
        operator: ComparisonOperator::Equal,
        right: SpecExpression::ProgramExpression(crate::kernel::program_expression::int32_literal(
            0,
        )),
    };
    let function = program_function(
        ProgramType::Int32,
        "provisional_loadability_probe",
        vec![program_parameter("data", ProgramType::Int32.ptr())],
        program_return(crate::kernel::program_expression::int32_literal(0)),
    )
    .with_contract(Vec::new(), vec![ensure], Vec::new(), Vec::new(), true);
    let base_assumptions = PureFactContext::new().assume_proposition(Proposition::MemoryLoadable {
        point: Default::default(),
        memory: memory.clone(),
        base: data.clone(),
        bytes: roots::stored(roots::int32_literal(8)),
        wide: false,
    });
    let element_loadable = Proposition::MemoryLoadable {
        point: Default::default(),
        memory,
        base: data.offset_by_int32_elements(crate::kernel::MachineOperandView::Shared(
            &roots::int32_literal(1),
        )),
        bytes: roots::stored(roots::int32_literal(4)),
        wide: false,
    };
    let mut work_by_size = Vec::new();
    for unrelated_count in [16, 64, 256, 1024] {
        let mut assumptions = base_assumptions.clone();
        for index in 0..unrelated_count {
            assumptions = assumptions.assume_proposition(Proposition::Predicate {
                name: format!("unrelated_{index}"),
                arguments: Vec::new(),
            });
        }
        let mut facts = crate::kernel::ExecutionFacts::new();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            add_verified_function_ensure_facts(
                &mut facts,
                &[],
                &state,
                &state,
                &function,
                &assumptions,
                &mut ExecutionBudget::new(),
            )
        });
        result.expect("the provisional ensure should lower");
        assert!(
            !facts
                .iter()
                .any(|fact| fact.proposition() == &element_loadable),
            "a value postcondition must not publish viewability"
        );
        work_by_size.push((unrelated_count, work));
    }

    let baseline = work_by_size[0].1.max(1);
    let largest = work_by_size.last().unwrap().1;
    assert!(
        largest <= baseline * 2,
        "provisional ensure work should be independent of unrelated facts: {work_by_size:?}"
    );
}

#[test]
fn specializing_an_ensure_does_not_index_unrelated_call_facts() {
    // Even a pure predicate lowers with its canonical state argument.
    let named = |name: &str| Proposition::Predicate {
        name: name.into(),
        arguments: vec![Term::ExecutionState(Box::new(ExecutionState::new()))],
    };
    let clause = |name: &str| SpecProposition::Predicate {
        name: name.into(),
        arguments: vec![],
        resource_state_dependent: false,
        resource_snapshot: None,
    };
    let ensure = SpecProposition::Implies(Box::new(clause("ready")), Box::new(clause("sent")));
    let function = program_function(
        ProgramType::Void,
        "publish_if_ready",
        vec![],
        program_return(program_void_value()),
    )
    .with_contract(vec![], vec![ensure], vec![], vec![], true);
    let state = ExecutionState::new();
    let samples = [1, 8, 64, 512].map(|size| {
        let mut base = PureFactContext::new();
        for i in 0..size {
            base = base.assume_proposition(named(&format!("other{i}")));
        }
        [false, true].map(|ready| {
            let context = if ready {
                base.clone().assume_proposition(named("ready"))
            } else {
                base.clone()
            };
            let mut facts = ExecutionFacts::new();
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                add_verified_function_ensure_facts(
                    &mut facts,
                    &[],
                    &state,
                    &state,
                    &function,
                    &context,
                    &mut ExecutionBudget::new(),
                )
            });
            result.unwrap();
            assert!(
                facts
                    .iter()
                    .any(|f| matches!(f.proposition(), Proposition::Implies(..)))
            );
            assert_eq!(
                facts.iter().any(|f| f.proposition() == &named("sent")),
                ready
            );
            work
        })
    });
    assert_eq!(samples, [samples[0]; 4]);
}

#[test]
fn each_postcondition_reads_only_its_new_call_facts() {
    let state = ExecutionState::new();
    let literal =
        |x| SpecExpression::ProgramExpression(crate::kernel::program_expression::int32_literal(x));
    for count in [8, 16, 32, 64] {
        let ensures = (0..count)
            .map(|i| SpecProposition::Comparison {
                left: literal(i),
                operator: ComparisonOperator::LessThan,
                right: literal(i + 1),
            })
            .collect();
        let function = program_function(
            ProgramType::Int32,
            "publish_facts",
            vec![],
            program_return(crate::kernel::program_expression::int32_literal(0)),
        )
        .with_contract(vec![], ensures, vec![], vec![], true);
        let mut facts = ExecutionFacts::new();
        crate::kernel::execution_facts::take_fact_reads();
        add_verified_function_ensure_facts(
            &mut facts,
            &[],
            &state,
            &state,
            &function,
            &PureFactContext::new(),
            &mut ExecutionBudget::new(),
        )
        .unwrap();
        let reads = crate::kernel::execution_facts::take_fact_reads();
        assert_eq!(facts.len(), count as usize);
        assert_eq!(reads, facts.len() - 1, "{count} postconditions");
    }
}
