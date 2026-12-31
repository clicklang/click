// Scaling tests of `src/kernel/eval/pointer_tags.rs` (module `exact_word_address_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::MachineCastSpelling;

#[test]
fn object_class_origin_lookup_is_independent_of_unrelated_facts() {
    use crate::kernel::effective_type::{CAccessClass, CScalarClass};
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = Address::symbolic(Variable(960010));
    let class = CAccessClass::Scalar(CScalarClass::Int);
    let word = t::uint64_var(Variable(960011));
    let premise = t::root_condition::uint64_equal(
        word.clone(),
        KernelTerm::rewritten_integer_address(
            MachineIntegerType::UInt64,
            &pointer,
            Some(class.clone()),
        ),
    );
    let mut costs = Vec::new();
    for size in [4, 16, 64, 256] {
        let mut context = PureFactContext::new().assume_condition_field(premise.clone(), true);
        for index in 0..size {
            context = context.assume_condition_field(
                t::root_condition::uint64_equal(
                    t::uint64_var(Variable(970000 + index)),
                    t::uint64_literal(index),
                ),
                true,
            );
        }
        let mut obligations = Vec::new();
        let (decoded, work) = crate::instrumentation::measure_deterministic_work(|| {
            cast_tagged_address_to_pointer_view(
                MachineOperandView::Shared(&word),
                &context,
                &mut obligations,
                ProgramType::Float64.ptr(),
            )
        });
        let decoded = decoded.unwrap().unwrap();
        assert_eq!(decoded.address(), &pointer);
        assert_eq!(decoded.object_class(), Some(class.clone()));
        assert!(obligations.is_empty());
        costs.push(work);
    }
    assert!(
        costs[0] > 0 && costs.iter().all(|cost| *cost <= costs[0] * 2),
        "{costs:?}"
    );
}

// A compound word's exact address is an indexed premise. Unrelated word
// equalities must neither be searched nor create conversion obligations.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn compound_word_address_lookup_skips_unrelated_equalities() {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = Address::symbolic(Variable(960001));
    let word = t::uint64_var(Variable(960002));
    let expressions = [
        t::uint64_binary(
            MachineBinaryOp::BitwiseAnd,
            word.clone(),
            t::uint64_literal(!3),
        ),
        t::uint64_binary(
            MachineBinaryOp::BitwiseOr,
            word,
            t::uint64_var(Variable(960003)),
        ),
    ];
    for expression in expressions {
        let fact = Proposition::condition_is(
            t::root_condition::uint64_equal(expression.clone(), t::integer_address(&pointer)),
            true,
        );
        let mut costs = Vec::new();
        for size in [16, 64, 256, 1024] {
            let mut assumptions = PureFactContext::new().assume_proposition(fact.clone());
            for index in 0..size {
                assumptions = assumptions.assume_condition_field(
                    t::root_condition::uint64_equal(
                        t::uint64_var(Variable(970000 + index)),
                        t::uint64_literal(index),
                    ),
                    true,
                );
            }
            let mut used = UsedFacts::new();
            let (form, work) = crate::instrumentation::measure_deterministic_work(|| {
                tagged_address_form_view(
                    MachineOperandView::Shared(&expression),
                    &assumptions,
                    &mut used,
                )
            });
            let form = form.expect("the exact address equation names the original pointer");
            assert_eq!(form.pointer, pointer);
            assert_eq!(form.tag.operand_view().uint64_constant(), Some(0));
            assert!(used.complete);
            assert_eq!(used.premises, vec![fact.clone()]);
            let mut obligations = Vec::new();
            assert_eq!(
                cast_tagged_address_to_pointer_view(
                    MachineOperandView::Shared(&expression),
                    &assumptions,
                    &mut obligations,
                    ProgramType::Int32.ptr()
                )
                .unwrap()
                .map(|value| value.address().clone()),
                Some(pointer.clone())
            );
            assert!(obligations.is_empty());
            costs.push(work);
        }
        assert!(
            costs[0] > 0 && costs.iter().all(|work| *work <= costs[0] * 2),
            "{costs:?}"
        );
    }
}

// Every address said of a word or of a word equal to it is found. The work
// follows how many those are, and not the other words' equations.
#[test]
fn all_forms_of_a_word_grow_with_its_own_equations() {
    let measure = |own: u64, unrelated: u64| {
        let _session = crate::kernel::VerificationSession::enter();
        let words = [960_031, 960_032].map(|id| t::uint64_var(Variable(id)));
        let carries = |word: &KernelTerm, id: u64| {
            t::root_condition::uint64_equal(
                word.clone(),
                t::uint64_binary(
                    MachineBinaryOp::Add,
                    t::integer_address(&Address::symbolic(Variable(id))),
                    t::uint64_literal(1),
                ),
            )
        };
        let mut context = PureFactContext::new().assume_condition_field(
            t::root_condition::uint64_equal(words[0].clone(), words[1].clone()),
            true,
        );
        for index in 0..own {
            let word = &words[usize::from(index % 2 == 0)];
            context = context.assume_condition_field(carries(word, 970_000 + index), true);
        }
        for index in 0..unrelated {
            let word = t::uint64_var(Variable(980_000 + index));
            context = context.assume_condition_field(carries(&word, 990_000 + index), true);
        }
        let (forms, work) = crate::instrumentation::measure_deterministic_work(|| {
            tagged_address_forms_view(MachineOperandView::Shared(&words[0]), &context)
        });
        assert_eq!(forms.len() as u64, own);
        work
    };
    let unrelated = [4, 16, 64, 256].map(|size| measure(2, size));
    assert!(
        unrelated[0] > 0 && unrelated.iter().all(|work| *work <= unrelated[0] + 32),
        "{unrelated:?}"
    );
    let own = [4, 16, 64].map(|size| measure(size, 4));
    assert!(own[1] <= own[0] * 6 && own[2] <= own[1] * 6, "{own:?}");
}

#[test]
fn bounded_symbolic_tag_lookup_ignores_unrelated_facts() {
    let costs = [4u64, 16, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let tag = t::int32_variable(980_021);
        let pointer = Address::symbolic(Variable(980_022));
        let mut context = PureFactContext::new()
            .assume_condition_field(
                t::root_condition::signed_less_equal(t::int32_literal(0), tag.clone()),
                true,
            )
            .assume_condition_field(
                t::root_condition::signed_less_equal(tag.clone(), t::int32_literal(1)),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::pointer_aligned(pointer.clone(), 8),
                true,
            );
        for index in 0..size {
            context = context.assume_condition_field(
                t::root_condition::uint64_equal(
                    t::uint64_var(Variable(990_000 + index)),
                    t::uint64_literal(index),
                ),
                true,
            );
        }
        let cleared = t::uint64_binary(
            MachineBinaryOp::BitwiseAnd,
            t::uint64_binary(
                MachineBinaryOp::BitwiseOr,
                t::integer_address(&pointer),
                t::legacy_cast(MachineCastSpelling::UInt64FromInt32, tag),
            ),
            t::uint64_literal(!3),
        );
        let (form, work) = crate::instrumentation::measure_deterministic_work(|| {
            tagged_address_form_view(
                MachineOperandView::Shared(&cleared),
                &context,
                &mut UsedFacts::new(),
            )
        });
        assert_eq!(form.unwrap().pointer, pointer);
        work
    });
    assert!(
        costs[0] > 0 && costs.iter().all(|work| *work <= costs[0] + 32),
        "{costs:?}"
    );
}

#[test]
fn shared_tag_bounds_reuse_growing_dags_across_contexts() {
    use crate::kernel::{KernelTerm, KernelTermExport};
    let mut samples = Vec::new();
    for size in [32, 128, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::UInt64;
        let mut root = t::uint64_binary(
            MachineBinaryOp::BitwiseAnd,
            t::uint64_var(Variable(985311)),
            t::uint64_literal(3),
        );
        let mut context = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for index in 0..size {
                context =
                    context
                        .clone()
                        .assume_proposition(crate::kernel::Proposition::condition_is(
                            crate::kernel::StoredConditionTerm::variable(Variable(985400 + index)),
                            true,
                        ));
                root = KernelTerm::machine_binary_shared(
                    ty,
                    MachineBinaryOp::BitwiseOr,
                    [root.clone(), root],
                );
                assert_eq!(tag_bound(MachineOperandView::Shared(&root)), Some(3));
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|p| p[1] <= p[0] * 5 + 100),
        "{samples:?}"
    );
}

#[test]
fn unknown_left_tag_bound_does_not_visit_the_right_dag() {
    use crate::kernel::{KernelTerm, KernelTermExport};
    let mut samples = Vec::new();
    for size in [8, 64, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::UInt64;
        let unknown = t::uint64_var(Variable(985312));
        let mut right = t::uint64_literal(3);
        for _ in 0..size {
            right = KernelTerm::machine_binary_shared(
                ty,
                MachineBinaryOp::BitwiseOr,
                [right.clone(), right],
            );
        }
        let root =
            KernelTerm::machine_binary_shared(ty, MachineBinaryOp::BitwiseOr, [unknown, right]);
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(tag_bound(MachineOperandView::Shared(&root)), None);
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    crate::instrumentation::assert_constant_work(&samples);
}

#[test]
fn cited_shared_tag_bounds_retain_growing_prefixes_and_selected_sources() {
    use crate::kernel::machine_integer::comparison::condition_for_operand_views;
    use crate::kernel::{KernelTerm, KernelTermExport};
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::UInt32;
        let mut root = t::uint32_var(Variable(985331));
        let one = t::uint32_literal(1);
        let mut context = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                root = KernelTerm::machine_binary_shared(
                    ty,
                    MachineBinaryOp::Multiply,
                    [root, one.clone()],
                );
                let converted = KernelTerm::machine_cast_shared(
                    MachineCastSpelling::UInt64From32,
                    ty,
                    MachineIntegerType::UInt64,
                    root.clone(),
                );
                assert_eq!(
                    tag_bound_citing(
                        MachineOperandView::Shared(&converted),
                        &context,
                        &mut UsedFacts::new()
                    ),
                    None
                );
                let upper = condition_for_operand_views(
                    ty,
                    CompareRelation::LessEqual,
                    [
                        MachineOperandView::Shared(&root),
                        MachineOperandView::Shared(&t::int32_literal(3)),
                    ],
                );
                context = context.clone().assume_condition_field(upper.clone(), true);
                let mut used = UsedFacts::new();
                assert_eq!(
                    tag_bound_citing(MachineOperandView::Shared(&converted), &context, &mut used),
                    Some(3)
                );
                assert!(
                    used.premises
                        .contains(&Proposition::condition_is(upper, true))
                );
                assert!(used.complete);
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|p| p[1] <= p[0] * 5 + 100),
        "{samples:?}"
    );
}

#[test]
fn retained_tag_forms_visit_shared_nodes_once_and_reuse_prefixes() {
    use crate::kernel::{KernelTerm, KernelTermExport};
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::UInt64;
        let context = PureFactContext::new().assume_condition_field(
            t::root_condition::uint64_equal(
                t::uint64_var(Variable(986021)),
                t::integer_address(&Address::symbolic(Variable(986022))),
            ),
            true,
        );
        let mut root = t::uint64_var(Variable(986020));
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                root = KernelTerm::machine_binary_shared(
                    ty,
                    MachineBinaryOp::Add,
                    [root.clone(), root],
                );
                assert!(
                    tagged_address_form_view(
                        MachineOperandView::Shared(&root),
                        &context,
                        &mut UsedFacts::new()
                    )
                    .is_none()
                );
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(
        samples[0] > 0 && samples.windows(2).all(|p| p[1] <= p[0] * 5 + 100),
        "{samples:?}"
    );
}

#[test]
fn mixed_tag_syntax_comparison_reuses_growing_shared_prefixes() {
    use crate::kernel::{KernelTerm, KernelTermExport, SharedMachineIntegerTerm};
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::UInt64;
        let opaque = Address::symbolic(Variable(986050));
        let mut left = t::integer_address(&opaque);
        let mut right = t::integer_address(&opaque);
        // Independently retaining the same address gives one producer.
        assert_eq!(left, right);
        let one = t::uint64_literal(1);
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                left = KernelTerm::machine_binary_shared(
                    ty,
                    MachineBinaryOp::Add,
                    [left, one.clone()],
                );
                right = KernelTerm::machine_binary_shared(
                    ty,
                    MachineBinaryOp::Add,
                    [right, one.clone()],
                );
                assert!(same_tag_syntax(
                    &SharedMachineIntegerTerm::from_shared(ty, left.clone()).unwrap(),
                    &SharedMachineIntegerTerm::from_shared(ty, right.clone()).unwrap()
                ));
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(
        samples[0] > 0 && samples.windows(2).all(|p| p[1] <= p[0] * 5 + 100),
        "{samples:?}"
    );
}
