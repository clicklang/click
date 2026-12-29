// Scaling tests for declared resource arguments. Included by
// src/kernel/functions/resource_argument_point_tests.rs.
use super::*;
use crate::kernel::{MachineOperandView, test_terms::int32_variable};

#[test]
fn a_specification_division_uses_only_its_own_domain() {
    let _session = crate::kernel::VerificationSession::enter();
    let entry = ExecutionState::new();
    let left = int32_variable(970_101);
    let right = int32_variable(970_102);
    let domain = |a: &KernelTerm, b: &KernelTerm| {
        Proposition::signed_division_exclusion_views(
            MachineIntegerType::Int32,
            MachineOperandView::Shared(a),
            MachineOperandView::Shared(b),
        )
    };
    let operand = |word| Box::new(SpecExpression::value(ExecutionValue::Shared(word)));
    let arguments = [SpecExpression::Divide(
        operand(left.clone()),
        operand(right.clone()),
    )];
    let mut baseline = None;
    let mut previous_cold = None;
    for size in [8, 32, 128] {
        let mut unrelated = PureFactContext::new();
        for i in 0..size {
            unrelated = unrelated.assume_proposition(domain(&left, &int32_variable(980_000 + i)));
        }
        let established = unrelated.clone().assume_proposition(domain(&left, &right));
        let evaluate = |context: &PureFactContext| {
            crate::instrumentation::measure_deterministic_work(|| {
                evaluate_function_declared_resource_spec(
                    &entry,
                    &entry,
                    ResourceAccessMode::Own,
                    ResourceFamily::Token,
                    "page",
                    &arguments,
                    &[ResourceStateSource::Current],
                    &[ProgramType::Int32],
                    None,
                    &SelectedResourceLoadValues::new(),
                    context,
                    &mut ExecutionBudget::beside_live_state(),
                )
                .unwrap()
            })
        };
        // The first miss builds the deferred stated-proposition index.
        // Include that cost once, then check the next miss on the same
        // context as well as the exact hit on its sibling.
        let (missing, cold) = evaluate(&unrelated);
        assert!(matches!(
            missing,
            Err(RuntimeError::InvalidContractResource(_))
        ));
        if let Some(previous) = previous_cold {
            assert!(cold <= 4 * previous, "size={size}, cold={cold}");
        }
        previous_cold = Some(cold);
        let (missing, miss) = evaluate(&unrelated);
        assert!(missing.is_err());
        let (present, hit) = evaluate(&established);
        present.expect("the signed overflow exclusion is sufficient");
        assert_eq!((miss, hit), *baseline.get_or_insert((miss, hit)));
    }
}

#[test]
fn abstract_argument_reads_index_the_recorded_object_on_hits_and_misses() {
    let _session = crate::kernel::VerificationSession::enter();
    let ty = abstract_parameter("T");
    let pointer = |i: u64| Address::symbolic(Variable(942_000 + i));
    let mut baseline = None;
    for n in [16, 64, 256] {
        let mut resources = ResourceContext::new();
        for i in 0..n {
            resources = resources.unchecked_with_fact(ResourceFact::view_memory(
                MemoryRange::access(pointer(i), ty),
            ));
        }
        let entry = ExecutionState::new()
            .with_memory(SymbolicMemory::new())
            .with_resource_context(resources);
        let context = PureFactContext::new();
        let evaluate = |i| {
            let goal = abstract_access(&entry, &pointer(i), ty);
            crate::instrumentation::measure_deterministic_work(|| {
                argument_reads_abstract_object(&entry, &entry, &goal, &context)
            })
        };
        let (present, hit) = evaluate(n - 1);
        let (missing, miss) = evaluate(n);
        assert!(present && !missing, "n={n}");
        let (first_hit, first_miss) = *baseline.get_or_insert((hit, miss));
        assert!(
            hit <= first_hit + 16 && miss <= first_miss + 16,
            "n={n} hit={hit} miss={miss}"
        );
    }
}
