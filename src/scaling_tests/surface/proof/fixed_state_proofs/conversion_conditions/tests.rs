use crate::kernel::test_terms as t;
use crate::surface::tests::raw_root_comparison;
#[test]
fn loadability_explanation_ignores_unrelated_objects() {
    let (values, state) = indexed_pointer_site();
    let expression = ProgramExpression::Variable("index".into());
    let site = StatedSite::new(StatedForm::ProgramExpression(&expression), &state, &values);
    let missing = Proposition::MemoryLoadable {
        point: Default::default(),
        memory: state.memory().clone(),
        base: pointer_base(&values),
        bytes: crate::kernel::StoredMachineTerm::from(4),
        wide: false,
    };
    let covering = Proposition::MemoryLoadable {
        point: Default::default(),
        memory: state.memory().clone(),
        base: pointer_base(&values),
        bytes: crate::kernel::StoredMachineTerm::from(8),
        wide: false,
    };
    let mut samples = Vec::new();
    let mut misses = Vec::new();
    for size in [8u64, 32, 128] {
        // Keep term-bridge imports cold at every sample size.
        crate::kernel::clear_machine_observation_memo();
        let mut context = PureFactContext::new();
        for index in 0..size {
            context = context.assume_proposition(Proposition::MemoryLoadable {
                point: Default::default(),
                memory: state.memory().clone(),
                base: Address::new(AddressBase::Heap(index), AddressOffset::constant(0)),
                bytes: crate::kernel::StoredMachineTerm::from(8),
                wide: false,
            });
        }
        let (explanation, miss_work) = crate::instrumentation::measure_deterministic_work(|| {
            loadability_explanation(&missing, &context, &site, &mut site.labels())
        });
        assert!(explanation.is_none());
        misses.push(miss_work);
        let with_range = context.assume_proposition(covering.clone());
        let (explanation, hit_work) = crate::instrumentation::measure_deterministic_work(|| {
            loadability_explanation(&missing, &with_range, &site, &mut site.labels())
        });
        assert!(explanation.is_some());
        samples.push(hit_work);
    }
    assert!(
        misses.iter().all(|work| *work == misses[0]),
        "miss work: {misses:?}"
    );
    crate::instrumentation::assert_constant_work(&samples);
}

/// Probing a step's open obligations and returning what a presentation owes
/// (`owing_definedness`) both keep every unestablished requirement, and
/// both scale with the requirements, not with the facts around them.
#[test]
fn scoped_obligation_probing_scales_with_requirements_not_ambient_facts() {
    for owing in [false, true] {
        check_obligation_collection_scaling(owing);
    }
}

fn check_obligation_collection_scaling(owing: bool) {
    let work = |requirements: u64, ambient: u64, related: bool| -> usize {
        let _session = crate::kernel::VerificationSession::enter();
        let (values, state) = indexed_pointer_site();
        let expression = ProgramExpression::Variable("index".into());
        let site = StatedSite::new(StatedForm::ProgramExpression(&expression), &state, &values);
        let mut context = PureFactContext::new();
        for i in 0..ambient {
            context = context.assume_condition_field(
                raw_root_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::LessThan,
                    &t::int32_variable(780_000 + i),
                    &t::int32_literal(1000),
                ),
                true,
            );
        }
        if related {
            for i in 0..ambient {
                let condition = Proposition::condition_is(
                    raw_root_comparison(
                        MachineIntegerType::Int32,
                        CompareRelation::LessThan,
                        &t::int32_variable(785_000 + i),
                        &t::int32_literal(i as u32),
                    ),
                    true,
                );
                context = context.assume_proposition(crate::kernel::quantifiers::test_forall(
                    crate::kernel::BinderName::written("other"),
                    Variable(785_000 + i),
                    crate::kernel::Sort::INT32,
                    Proposition::Implies(Box::new(condition.clone()), Box::new(condition)),
                ));
            }
        }
        // The context lazily keys facts admitted since its last query. Charge
        // that one-time construction separately from the obligation checks.
        let (_, startup) = crate::instrumentation::measure_deterministic_work(|| {
            context.build_stated_proposition_index();
        });
        assert!(
            startup <= ambient as usize * 32 + 64,
            "index startup: {startup}"
        );
        let obligations = (0..requirements)
            .map(|i| {
                crate::kernel::ProofObligation::verification_condition(
                    crate::kernel::quantifiers::test_forall(
                        crate::kernel::BinderName::written("k"),
                        Variable(790_000 + i),
                        crate::kernel::Sort::ProgramInteger(
                            crate::kernel::MachineIntegerType::Int32,
                        ),
                        Proposition::condition_is(
                            raw_root_comparison(
                                MachineIntegerType::Int32,
                                CompareRelation::LessThan,
                                &t::int32_variable(790_000 + i),
                                &t::int32_literal(255),
                            ),
                            true,
                        ),
                    ),
                )
            })
            .collect::<Vec<_>>();
        let ((result, collected), work) =
            crate::instrumentation::measure_deterministic_work(|| {
                if owing {
                    let (result, owed) = owing_definedness(|| {
                        refuse_unproved_conversion_bounds(&obligations, &context, &site)
                    });
                    let owed = owed
                        .iter()
                        .map(|obligation| obligation.proposition().clone())
                        .collect::<Vec<_>>();
                    (result, owed)
                } else {
                    let (result, probe) =
                        crate::surface::proof::execution_planning::probe_open_obligations(|| {
                            refuse_unproved_conversion_bounds(&obligations, &context, &site)
                        });
                    let recorded = probe
                        .recorded
                        .into_iter()
                        .map(|requirement| requirement.proposition)
                        .collect::<Vec<_>>();
                    (result, recorded)
                }
            });
        result.unwrap();
        assert_eq!(collected.len(), requirements as usize);
        for (collected, obligation) in collected.iter().zip(&obligations) {
            assert_eq!(collected, obligation.proposition());
        }
        work
    };
    let selected = [4, 16, 64, 256].map(|n| work(n, 0, false));
    for pair in selected.windows(2) {
        assert!(
            pair[1] <= pair[0] * 5 + 64,
            "requirements (owing: {owing}): {selected:?}"
        );
    }
    let ambient = [4, 16, 64, 256].map(|n| work(4, n, false));
    assert!(
        ambient.iter().all(|n| *n <= ambient[0] + 64),
        "ambient (owing: {owing}): {ambient:?}"
    );
    let related = [4, 16, 64, 256].map(|n| work(4, n, true));
    assert!(
        related.iter().all(|n| *n <= related[0] + 64),
        "same-shape universal facts (owing: {owing}): {related:?}"
    );
}
