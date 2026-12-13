use super::*;
use crate::kernel::test_terms::{int32_literal, int32_var, root_condition, stored};

#[test]
fn iterated_projection_does_not_walk_the_range_or_unrelated_resources() {
    use crate::kernel::{ExecutionValue, IteratedProjection, IteratedSpec, MemorySegment};

    let data = Address::symbolic(Variable(9_965_000));
    let guards = Address::symbolic(Variable(9_965_001));
    let local = |name: &str| ProgramExpression::Variable(name.into());
    let projection = IteratedProjection {
        spec: IteratedSpec {
            owner: "cells".into(),
            element: MemorySegment::new(
                local("data"),
                ProgramExpression::value(crate::kernel::int32(0u32)),
                local("count"),
            )
            .with_element_width(4),
            stride: 1,
            start_offset: 0,
            end_offset: 1,
            guard_base: local("guards"),
            guard_cell_type: ProgramType::Int32,
            guard_cell_width: 4,
            holds_when_equal: true,
            guard_value: ProgramExpression::value(crate::kernel::int32(0u32)),
        },
        parameters: ["data", "guards", "count"].map(Into::into).into(),
    };
    let mut samples = Vec::new();
    for (width, unrelated) in [(4u32, 4), (256, 32), (16_384, 128)] {
        let resources = ResourceContext::new().unchecked_with_facts((0..unrelated).map(|index| {
            ResourceFact::own(Resource::Token {
                name: format!("unrelated{index}"),
                arguments: Vec::new().into(),
            })
        }));
        let state = ExecutionState::new().with_resource_context(resources);
        let arguments = vec![
            ExecutionValue::from(ProgramValue::typed_pointer(
                data.clone(),
                ProgramType::Int32Pointer,
            )),
            ExecutionValue::from(ProgramValue::typed_pointer(
                guards.clone(),
                ProgramType::Int32Pointer,
            )),
            ExecutionValue::from(crate::kernel::int32(width)),
        ];
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::functions::evaluate_iterated_projection(
                &state,
                &projection,
                arguments,
                &mut ExecutionBudget::default(),
            )
        });
        let Some(Resource::Iterated(clause)) = result.unwrap() else {
            panic!("expected the complete iterated clause");
        };
        assert_eq!(
            clause.upper(),
            &crate::kernel::test_terms::stored(crate::kernel::test_terms::int32_literal(width))
        );
        assert!(clause.holes().is_empty());
        samples.push(work);
    }
    assert_eq!(samples, [samples[0]; 3]);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn iterated_exposure_preserves_the_frame_without_admission_or_normalization() {
    for unfold_clause in [false, true] {
        for axis in ["owners", "aliases", "same-block aliases", "range premises"] {
            let mut samples = Vec::new();
            let mut preparation = Vec::new();
            for count in [4_u64, 16, 64] {
                let _session = crate::kernel::VerificationSession::enter();
                let base = Address::new(AddressBase::Heap(9_970_000), AddressOffset::constant(0));
                let guards = Address::new(
                    "local:iterated-exposure-guards".into(),
                    AddressOffset::constant(0),
                );
                let template = IteratedMemory::new(
                    "cells",
                    base.clone(),
                    4,
                    1,
                    0,
                    1,
                    int32_literal(0),
                    int32_literal(4),
                    IteratedGuard::new(
                        guards.clone(),
                        ProgramType::Int32,
                        4,
                        true,
                        int32_literal(0),
                    ),
                )
                .unwrap();
                let mut facts = PureFactContext::new();
                let mut owners = Vec::new();
                for index in 0..count {
                    if axis == "owners" {
                        owners.push(ResourceFact::own_memory(MemoryRange::new(
                            base.clone(),
                            crate::kernel::MachineOperandView::Old(&(32 + index as u32 * 2).into()),
                            crate::kernel::MachineOperandView::Old(&(33 + index as u32 * 2).into()),
                        )));
                    } else if axis != "range premises" {
                        let alias = if axis == "aliases" {
                            Address::symbolic(Variable(9_980_000 + index))
                        } else {
                            base.with_offset(AddressOffset::variable(Variable(9_980_000 + index)))
                        };
                        facts = facts.assume_condition_field(
                            StoredConditionTerm::address_equal(&base.clone(), &alias),
                            true,
                        );
                    }
                }
                // A retained owner and its supported observation share the data
                // block. Neither its identity nor its dependency may be rebuilt.
                let retained = ResourceFact::own_memory(MemoryRange::new(
                    base.clone(),
                    crate::kernel::MachineOperandView::Old(&200u32.into()),
                    crate::kernel::MachineOperandView::Old(&201u32.into()),
                ));
                owners.push(retained.clone());
                let (resources, inserted) = ResourceContext::new_with_equalities(&facts)
                    .unchecked_with_facts_and_occurrences(owners);
                let retained_source = inserted.last().unwrap().1;
                let memory = SymbolicMemory::new()
                    .with_block(guards.base.clone(), 16)
                    .initialize_scalar_array(
                        &guards,
                        ProgramType::Int32,
                        4,
                        crate::kernel::int32(0u32),
                        false,
                    )
                    .unwrap();
                let (resources, observed) = resources
                    .unchecked_with_supported_facts_from_occurrence_with_memory_and_occurrences(
                        retained_source,
                        &retained,
                        [ResourceFact::view_memory(MemoryRange::new(
                            base.clone(),
                            crate::kernel::MachineOperandView::Old(&200u32.into()),
                            crate::kernel::MachineOperandView::Old(&201u32.into()),
                        ))],
                        &memory,
                    );
                let view = observed[0].1;
                let resources = resources.unchecked_with_facts([
                    ResourceFact::own_memory(template.guard_range()),
                    ResourceFact::own(Resource::iterated(template.clone())),
                ]);
                resources.synchronize_memory_equalities(&facts);
                let state = ExecutionState::new()
                    .with_memory(memory)
                    .with_resource_context(resources);
                if unfold_clause && axis == "range premises" {
                    for premise in 0..count {
                        let var = Variable(9_990_000);
                        let index = int32_var(var);
                        let lower =
                            root_condition::signed_less_equal(int32_literal(1), index.clone());
                        let upper = root_condition::signed_less_than(
                            index.clone(),
                            int32_literal(32 + premise as u32),
                        );
                        let cell =
                            guard_cell_value(&state, &template, &stored(index), &facts).unwrap();
                        facts = facts.assume_proposition(crate::kernel::quantifiers::test_forall(
                            Default::default(),
                            var,
                            Sort::ProgramInt32,
                            Proposition::Implies(
                                Box::new(Proposition::And(
                                    Box::new(Proposition::condition_is(lower, true)),
                                    Box::new(Proposition::condition_is(upper, true)),
                                )),
                                Box::new(Proposition::condition_is(
                                    cell.compare(CompareRelation::Equal, &0u32.into()).unwrap(),
                                    true,
                                )),
                            ),
                        ));
                    }
                    assert!(
                        prepare_iterated_clause_unfold(&state, &template, &facts).is_err(),
                        "a different range is not the explicit whole-range premise"
                    );
                }
                if unfold_clause {
                    // Whole-clause unfolding's explicit whole-range premise: a selected
                    // element's known value alone does not prove every guard.
                    let var = Variable(9_990_000);
                    let index = int32_var(var);
                    let lower = root_condition::signed_less_equal(int32_literal(0), index.clone());
                    let upper = root_condition::signed_less_than(index.clone(), int32_literal(4));
                    let hypotheses = facts
                        .clone()
                        .assume_condition_field(lower.clone(), true)
                        .assume_condition_field(upper.clone(), true);
                    let value =
                        guard_cell_value(&state, &template, &stored(index), &hypotheses).unwrap();
                    facts = facts.assume_proposition(crate::kernel::quantifiers::test_forall(
                        Default::default(),
                        var,
                        Sort::ProgramInt32,
                        Proposition::Implies(
                            Box::new(Proposition::And(
                                Box::new(Proposition::condition_is(lower, true)),
                                Box::new(Proposition::condition_is(upper, true)),
                            )),
                            Box::new(Proposition::condition_is(
                                value.compare(CompareRelation::Equal, &0u32.into()).unwrap(),
                                true,
                            )),
                        ),
                    ));
                }
                let range = if unfold_clause {
                    template.covering_range().unwrap()
                } else {
                    template.element_range(MachineOperandView::Shared(&int32_literal(1)))
                };
                let step = if unfold_clause {
                    IteratedStep::UnfoldClause {
                        template: template.clone(),
                    }
                } else {
                    IteratedStep::UnfoldSlot {
                        template: template.clone(),
                        index: 1u32.into(),
                    }
                };
                let prepared = if unfold_clause {
                    let (prepared, work) =
                        crate::instrumentation::measure_deterministic_work(|| {
                            prepare_iterated_clause_unfold(&state, &template, &facts).unwrap()
                        });
                    preparation.push(work);
                    Some(prepared)
                } else {
                    None
                };
                let (next, work) = crate::instrumentation::measure_deterministic_work(|| {
                    let _fast = crate::kernel::search::FastOperationScope::enter(
                        "iterated footprint exposure",
                    );
                    let next = match prepared {
                        Some(prepared) => state.clone().with_resource_context(prepared.install()),
                        None => apply_iterated_step(&state, &step, &facts).unwrap(),
                    };
                    assert!(
                        next.resources()
                            .satisfies_fact(&ResourceFact::own_memory(range), &facts)
                    );
                    next
                });
                assert_eq!(
                    next.resources().owned_fact_for_occurrence(retained_source),
                    Some(&retained)
                );
                assert!(next.resources().view_fact_for_occurrence(view).is_some());
                let removed = next
                    .resources()
                    .clone()
                    .without_exact_representation_for_occurrence(retained_source)
                    .unwrap();
                assert!(removed.view_fact_for_occurrence(view).is_none());
                assert!(
                    state
                        .resources()
                        .contains_exact_representation(&ResourceFact::own(Resource::iterated(
                            template
                        )))
                );
                assert!(apply_iterated_step(&next, &step, &facts).is_err());
                samples.push(work);
            }
            eprintln!(
                "iterated exposure unfold_clause={unfold_clause}, {axis}: {samples:?}; guard preparation={preparation:?}"
            );
            assert!(
                preparation.iter().all(|work| *work <= preparation[0] + 32),
                "unfold_clause guard preparation {axis}: {preparation:?}"
            );
            assert!(
                samples.iter().all(|work| *work <= samples[0] + 64),
                "{unfold_clause}, {axis}: {samples:?}"
            );
        }
    }
}

#[test]
fn indexed_slot_selection_ignores_other_clauses_at_the_same_base() {
    let template = |lower: u32| {
        IteratedMemory::new(
            "slots",
            Address::symbolic(Variable(8_000)),
            4,
            2,
            0,
            2,
            int32_literal(lower),
            int32_literal(lower + 2),
            IteratedGuard::new(
                Address::symbolic(Variable(8_001)),
                ProgramType::Int32,
                4,
                true,
                int32_literal(0),
            ),
        )
        .unwrap()
    };
    let selected = template(0);
    let missing = template(1);
    let held = ResourceFact::own(Resource::iterated(selected.with_hole(0u32.into())));
    let mut samples = Vec::new();
    for size in [4, 16, 64, 256] {
        let resources = (1..=size).fold(
            ResourceContext::new().unchecked_with_fact(held.clone()),
            |resources, i| {
                resources
                    .unchecked_with_fact(ResourceFact::own(Resource::iterated(template(2 * i))))
            },
        );
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(resources.owned_iterated_clause(&selected), Ok(&held));
            assert!(resources.owned_iterated_clause(&missing).is_err());
        });
        samples.push(work);
        let ambiguous =
            resources.unchecked_with_fact(ResourceFact::own(Resource::iterated(selected.clone())));
        assert!(ambiguous.owned_iterated_clause(&selected).is_err());
    }
    assert!(
        samples.iter().all(|&work| work <= samples[0] + 8),
        "{samples:?}"
    );
}
