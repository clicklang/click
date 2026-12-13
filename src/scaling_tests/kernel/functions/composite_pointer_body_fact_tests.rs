// Scaling tests of `src/kernel/functions.rs` (module `composite_pointer_body_fact_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::{CompareRelation, MachineIntegerType};

// A fold's packed-word equation can use a new name for a checked copy.
// Rewriting that name must remain scoped, full-width, and independent
// of unrelated facts. No memory observation or ownership is invented.
#[test]
fn fold_copied_wide_word_preserves_scope_width_and_scales() {
    let _session = crate::kernel::VerificationSession::enter();
    let word = OldMachineTerm::var(Variable(710_000));
    let copied = OldMachineTerm::var(Variable(710_001));
    let changed = OldMachineTerm::var(Variable(710_002));
    let address = OldMachineTerm::IntegerAddress(
        Box::new(Address::symbolic(Variable(710_003))),
        crate::kernel::AddressObjectClass::NONE,
    );
    let packed = |word: &OldMachineTerm| {
        Proposition::condition_is(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int64,
                CompareRelation::Equal,
                [
                    crate::kernel::MachineOperandView::Old(word),
                    crate::kernel::MachineOperandView::Old(&OldMachineTerm::written_binary(
                        MachineIntegerType::UInt64,
                        MachineBinaryOp::Add,
                        address.clone(),
                        OldMachineTerm::written_binary(
                            MachineIntegerType::UInt64,
                            MachineBinaryOp::BitwiseAnd,
                            word.clone(),
                            OldMachineTerm::uint64_constant(1),
                        ),
                    )),
                ],
            ),
            true,
        )
    };
    let alias = Proposition::condition_is(
        crate::kernel::StoredConditionTerm::from_written_machine_comparison(
            MachineIntegerType::Int64,
            CompareRelation::Equal,
            [
                crate::kernel::MachineOperandView::Old(&copied),
                crate::kernel::MachineOperandView::Old(&word),
            ],
        ),
        true,
    );
    // Force the selected-alias route rather than general condition reasoning.
    let parent = PureFactContext::new()
        .defer_non_exact_condition_reasoning()
        .assume_proposition(packed(&word));
    let context = parent.clone().assume_proposition(alias.clone());
    assert!(resource_body_fact_is_established(
        &context,
        &packed(&copied)
    ));
    assert!(!resource_body_fact_is_established(
        &parent,
        &packed(&copied)
    ));
    assert!(!resource_body_fact_is_established(
        &context,
        &packed(&changed)
    ));
    assert!(!resource_body_fact_is_established(
        &PureFactContext::new().assume_proposition(alias),
        &packed(&copied),
    ));
    let mut previous = None;
    for count in [4_u64, 16, 64, 256] {
        let mut padded = context.clone();
        for index in 0..count {
            padded = padded.assume_proposition(Proposition::condition_is(
                crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    MachineIntegerType::Int64,
                    CompareRelation::Equal,
                    [
                        crate::kernel::MachineOperandView::Old(&OldMachineTerm::var(Variable(
                            720_000 + index,
                        ))),
                        crate::kernel::MachineOperandView::Old(&OldMachineTerm::uint64_constant(
                            index,
                        )),
                    ],
                ),
                true,
            ));
        }
        padded.build_stated_proposition_index();
        let (proved, work) = crate::instrumentation::measure_deterministic_work(|| {
            resource_body_fact_is_established(&padded, &packed(&copied))
        });
        assert!(proved);
        if let Some(previous) = previous {
            assert!(work <= previous + 64, "{count}: {work} after {previous}");
        }
        previous = Some(work);
    }
}

/// A 32-bit equality between two 64-bit words is not the 64-bit alias the
/// fold needs. Debug builds refuse the mixed-width context outright; a
/// release build must still not establish the fact through it.
#[test]
#[cfg_attr(
    debug_assertions,
    should_panic(expected = "a variable used at another width")
)]
fn a_narrow_equality_between_wide_words_is_not_an_alias() {
    let _session = crate::kernel::VerificationSession::enter();
    let word = OldMachineTerm::var(Variable(730_000));
    let copied = OldMachineTerm::var(Variable(730_001));
    let address = OldMachineTerm::IntegerAddress(
        Box::new(Address::symbolic(Variable(730_003))),
        crate::kernel::AddressObjectClass::NONE,
    );
    let packed = |word: &OldMachineTerm| {
        Proposition::condition_is(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int64,
                CompareRelation::Equal,
                [
                    crate::kernel::MachineOperandView::Old(word),
                    crate::kernel::MachineOperandView::Old(&OldMachineTerm::written_binary(
                        MachineIntegerType::UInt64,
                        MachineBinaryOp::Add,
                        address.clone(),
                        OldMachineTerm::written_binary(
                            MachineIntegerType::UInt64,
                            MachineBinaryOp::BitwiseAnd,
                            word.clone(),
                            OldMachineTerm::uint64_constant(1),
                        ),
                    )),
                ],
            ),
            true,
        )
    };
    let narrow = PureFactContext::new()
        .defer_non_exact_condition_reasoning()
        .assume_proposition(packed(&word))
        .assume_proposition(Proposition::condition_is(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    crate::kernel::MachineOperandView::Old(&copied),
                    crate::kernel::MachineOperandView::Old(&word),
                ],
            ),
            true,
        ));
    assert!(!resource_body_fact_is_established(
        &narrow,
        &packed(&copied)
    ));
}

#[test]
fn fold_nonnull_fact_uses_an_exact_composite_pointer_alias() {
    let model = Address::symbolic(Variable(700));
    let program = Address::new(
        AddressBase::Symbolic(Variable(701)),
        AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(702)), 4),
    );
    let null = Address::null();
    let alias = pointer_fact(&model, &program, true);
    let nonnull = pointer_fact(&model, &null, false);
    let needed = pointer_fact(&program, &null, false);
    let context = PureFactContext::new()
        .assume_proposition(alias.clone())
        .assume_proposition(nonnull.clone());
    assert!(resource_body_fact_is_established(&context, &needed));
    assert!(!resource_body_fact_is_established(
        &context,
        &pointer_fact(&program, &null, true),
    ));
    assert!(!resource_body_fact_is_established(
        &PureFactContext::new().assume_proposition(alias.clone()),
        &needed,
    ));
    assert!(!resource_body_fact_is_established(
        &PureFactContext::new().assume_proposition(nonnull.clone()),
        &needed,
    ));
    let parent_fact = |pointer: &Address, value: u32| {
        Proposition::condition_is(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    crate::kernel::MachineOperandView::Old(
                        &OldMachineTerm::ClickFunctionApplication {
                            name: "parent_is".into(),
                            arguments: vec![PureFunctionArgument::Value(
                                ProgramValue::typed_pointer(
                                    pointer.clone(),
                                    ProgramType::Int32Pointer,
                                ),
                            )],
                            declared: crate::kernel::DeclaredResultType::int32(),
                        },
                    ),
                    crate::kernel::MachineOperandView::Old(&OldMachineTerm::constant(value)),
                ],
            ),
            true,
        )
    };
    let model_parent = parent_fact(&model, 1);
    let needed_parent = parent_fact(&program, 1);
    let context = context.assume_proposition(model_parent.clone());
    assert!(!resource_body_fact_is_established(&context, &needed_parent));
    // A pure pointer argument observes the complete value; a numeric address
    // alias suffices for nonnull above, but cannot rewrite this argument.
    let context = context.assume_condition_field(
        StoredConditionTerm::reduced_pointer_equal(
            &Pointer::new(model.clone(), ProgramType::Int32Pointer),
            &Pointer::new(program.clone(), ProgramType::Int32Pointer),
        ),
        true,
    );
    assert!(resource_body_fact_is_established(&context, &needed_parent));
    assert!(!resource_body_fact_is_established(
        &context,
        &parent_fact(&program, 0)
    ));
    assert!(!resource_body_fact_is_established(
        &PureFactContext::new().assume_proposition(model_parent),
        &needed_parent,
    ));
    let mut work = Vec::new();
    for count in [16, 64, 256] {
        let mut padded = context.clone();
        for index in 0..count {
            padded = padded.assume_proposition(pointer_fact(
                &Address::symbolic(Variable(10_000 + index)),
                &Address::symbolic(Variable(20_000 + index)),
                true,
            ));
            padded = padded.assume_proposition(pointer_fact(
                &Address::symbolic(Variable(30_000 + index)),
                &null,
                true,
            ));
        }
        // Charge the deferred insertion of these new facts to building
        // the context, then measure only the fold's indexed query.
        padded.build_stated_proposition_index();
        let (proved, units) = crate::instrumentation::measure_deterministic_work(|| {
            let proved = resource_body_fact_is_established(&padded, &needed);
            assert!(resource_body_fact_is_established(&padded, &needed_parent));
            assert!(!resource_body_fact_is_established(
                &padded,
                &parent_fact(&program, 0)
            ));
            assert!(!resource_body_fact_is_established(
                &padded,
                &pointer_fact(&program, &null, true),
            ));
            proved
        });
        assert!(proved);
        work.push(units);
    }
    for pair in work.windows(2) {
        assert!(
            pair[1] <= pair[0] * 2 + 8,
            "unrelated aliases increased fold work: {work:?}"
        );
    }
}

#[test]
fn binding_free_scalar_facts_do_not_prepare_unused_arm_memory() {
    for size in [16u64, 64, 256, 1024] {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::symbolic(Variable(718_000));
        let state = ExecutionState::new().with_local(
            "p",
            ProgramValue::typed_pointer(pointer, ProgramType::Int32Pointer),
        );
        let arm = ResourceMatchArm {
            variant: "Held".into(),
            bindings: vec![],
            binding_types: vec![],
            binding_variables: vec![],
            children: vec![],
            contains: (0..size)
                .map(|index| {
                    ResourceSpec::owned_memory(MemorySegment::new(
                        ProgramExpression::value(ProgramValue::typed_pointer(
                            Address::symbolic(Variable(719_000 + index)),
                            ProgramType::Int32Pointer,
                        )),
                        crate::kernel::program_expression::int32_literal(0),
                        crate::kernel::program_expression::int32_literal(1),
                    ))
                })
                .collect(),
            facts: vec![SpecProposition::Comparison {
                left: SpecExpression::ProgramExpression(
                    crate::kernel::program_expression::variable("p"),
                ),
                operator: ComparisonOperator::NotEqual,
                right: SpecExpression::ProgramExpression(
                    crate::kernel::program_expression::int32_literal(0),
                ),
            }],
        };
        let (facts, work) = crate::instrumentation::measure_deterministic_work(|| {
            arm_binding_free_facts(&state, &arm, &PureFactContext::new()).collect::<Vec<_>>()
        });
        assert_eq!(facts.len(), 1);
        assert!(matches!(&facts[0], Proposition::ConditionIs(_, false)));
        assert!(work <= 128, "{size} unused clauses: {work}");
    }
}

#[test]
fn arm_refutation_stops_before_unneeded_memory_facts() {
    for size in [16u64, 64, 256, 1024] {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new().with_local(
            "p",
            ProgramValue::typed_pointer(Address::null(), ProgramType::Int32Pointer),
        );
        let arm = ResourceMatchArm {
            variant: "Held".into(),
            bindings: vec![],
            binding_types: vec![],
            binding_variables: vec![],
            children: vec![],
            contains: (0..size)
                .map(|index| {
                    ResourceSpec::owned_memory(MemorySegment::new(
                        ProgramExpression::value(ProgramValue::typed_pointer(
                            Address::symbolic(Variable(719_000 + index)),
                            ProgramType::Int32Pointer,
                        )),
                        crate::kernel::program_expression::int32_literal(0),
                        crate::kernel::program_expression::int32_literal(1),
                    ))
                })
                .collect(),
            facts: vec![
                SpecProposition::Comparison {
                    left: SpecExpression::ProgramExpression(
                        crate::kernel::program_expression::variable("p"),
                    ),
                    operator: ComparisonOperator::NotEqual,
                    right: SpecExpression::ProgramExpression(
                        crate::kernel::program_expression::int32_literal(0),
                    ),
                },
                SpecProposition::Comparison {
                    left: SpecExpression::ProgramExpression(ProgramExpression::Load(Box::new(
                        crate::kernel::program_expression::variable("p"),
                    ))),
                    operator: ComparisonOperator::Equal,
                    right: SpecExpression::ProgramExpression(
                        crate::kernel::program_expression::int32_literal(0),
                    ),
                },
            ],
        };
        let (refuted, work) = crate::instrumentation::measure_deterministic_work(|| {
            arm_is_refuted_by_a_binding_free_fact(
                &state,
                &arm,
                &PureFactContext::new(),
                &PureFactContext::new(),
            )
        });
        assert!(refuted);
        assert!(work <= 128, "{size} unused clauses: {work}");
    }
}

#[test]
fn numeric_resource_facts_do_not_repeat_the_canonical_read_walk() {
    let mut costs = Vec::new();
    for size in [2u64, 4, 8, 16] {
        let _session = crate::kernel::VerificationSession::enter();
        let input = |name| {
            Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::scale_int32(OldMachineTerm::var(Variable(name)), 4),
            )
        };
        let word = input(719_100);
        let context = PureFactContext::new()
            .allow_symbolic_contract_loads()
            .keep_spec_loads_symbolic()
            .prefer_symbolic_external_loads();
        let definition = CompositeResourceDefinition::new(
            "unrelated_word",
            vec![program_parameter("slot", ProgramType::UInt64Pointer)],
            None,
            false,
            vec![ResourceSpec::owned_memory(MemorySegment {
                uninitialized: false,
                value_runs: Default::default(),
                base: crate::kernel::program_expression::variable("slot"),
                start: crate::kernel::program_expression::int32_literal(0),
                end: crate::kernel::program_expression::int32_literal(1),
                element_width: 8,
                guard: None,
            })],
            vec![],
        );
        let residual = ResourceContext::new().unchecked_with_facts((0..size).map(|i| {
            ResourceFact::own(Resource::Composite {
                name: "unrelated_word".into(),
                arguments: vec![
                    ProgramValue::typed_pointer(input(720_000 + i), ProgramType::UInt64Pointer)
                        .into(),
                ]
                .into(),
            })
        }));
        let kept = crate::kernel::primitives::CallKeptOwnership::new(
            residual,
            crate::kernel::primitives::CallKeptRanges::new(
                ResourceContext::new(),
                vec![],
                Some([definition].into()),
            ),
            &context,
        );
        let memory = SymbolicMemory::new().with_call_memory_havoc(
            Variable(719_101),
            &[MemoryRange::new_with_element_width(
                input(719_102),
                crate::kernel::MachineOperandView::Old(&0u32.into()),
                crate::kernel::MachineOperandView::Old(&1u32.into()),
                8,
            )],
            &context,
            Some(&kept),
        );
        // Each query uses another unconstrained address in the same block,
        // so the canonical walk cannot be warmed by the preceding measurement.
        let (_, canonical_work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::memory_history::canonicalize_atomic_loads(&OldMachineTerm::read_named(
                ProgramPoint::at(&(crate::kernel::intern_memory_ref(&memory))),
                Box::new(input(719_104)),
                LoadKind::Bits64,
            ))
        });
        let state = ExecutionState::new().with_memory(memory).with_local(
            "p",
            ProgramValue::typed_pointer(word, ProgramType::UInt64Pointer),
        );
        let arm = ResourceMatchArm {
            variant: "Held".into(),
            bindings: vec![],
            binding_types: vec![],
            binding_variables: vec![],
            children: vec![],
            contains: vec![ResourceSpec::owned_memory(MemorySegment {
                uninitialized: false,
                value_runs: Default::default(),
                base: crate::kernel::program_expression::variable("p"),
                start: crate::kernel::program_expression::int32_literal(0),
                end: crate::kernel::program_expression::int32_literal(1),
                element_width: 8,
                guard: None,
            })],
            facts: vec![SpecProposition::Comparison {
                left: SpecExpression::ProgramExpression(ProgramExpression::Load(Box::new(
                    crate::kernel::program_expression::variable("p"),
                ))),
                operator: ComparisonOperator::Equal,
                right: SpecExpression::ProgramExpression(ProgramExpression::value(
                    ProgramValue::uint64_literal(0),
                )),
            }],
        };
        let publishing_state = state.clone().with_local(
            "p",
            ProgramValue::typed_pointer(input(719_103), ProgramType::UInt64Pointer),
        );
        let (published, publication_work) =
            crate::instrumentation::measure_deterministic_work(|| {
                lower_selected_resource_body_clauses(
                    &publishing_state,
                    &arm.facts,
                    Some("Held"),
                    &BTreeMap::new(),
                    &BTreeMap::new(),
                    &context,
                    None,
                    &mut ExecutionBudget::default(),
                )
            });
        assert!(published.is_ok(), "{published:?}");
        costs.push([canonical_work, publication_work]);
    }
    assert!(
        costs
            .iter()
            .all(|[canonical, published]| *published <= canonical + 256),
        "[canonical, published]: {costs:?}"
    );
}
