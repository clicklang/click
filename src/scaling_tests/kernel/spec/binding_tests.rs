use super::*;
use crate::kernel::test_terms::{int32_var, int64_literal, retained_int64, retained_uint64};

#[test]
fn let_binding_chains_retain_shared_prefixes_beside_unrelated_locals() {
    for signed in [false, true] {
        let wrap = |value| {
            if signed {
                ProgramValue::Int64(retained_int64(value))
            } else {
                ProgramValue::UInt64(retained_uint64(value))
            }
        };
        for nested_values in [false, true] {
            for unrelated in [0, 128, 512] {
                let mut previous = None;
                for size in [16, 64, 256] {
                    let _session = VerificationSession::enter();
                    let mut state =
                        ExecutionState::new().with_local("x", wrap(int32_var(Variable(992410))));
                    for index in 0..unrelated {
                        state.locals.set(format!("other_{index}"), int32(index));
                    }
                    let one = || SpecExpression::value(wrap(int64_literal(1)));
                    let expression = if nested_values {
                        let mut value = name("x");
                        for _ in 0..size {
                            value = bind("v", value, add(name("v"), one()));
                        }
                        value
                    } else {
                        let mut body = name(&format!("v{}", size - 1));
                        for index in (0..size).rev() {
                            let source = if index == 0 {
                                name("x")
                            } else {
                                name(&format!("v{}", index - 1))
                            };
                            body = bind(&format!("v{index}"), add(source, one()), body);
                        }
                        body
                    };
                    let exports = KernelTermExport::machine_export_count();
                    let ((path, work), map_work) =
                        crate::persistent::measure_persistent_work(|| {
                            crate::instrumentation::measure_deterministic_work(|| {
                                evaluate(SpecScope::unbound(&state, None), &expression)
                            })
                        });
                    assert!(matches!(path.value, SpecValue::Shared(_)));
                    assert_eq!(path.obligations.len(), if signed { size } else { 0 });
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                    eprintln!(
                        "size={size}, signed={signed}, nested={nested_values}, unrelated={unrelated}, work={work}, map={map_work}"
                    );
                    if let Some(previous) = previous {
                        assert!(
                            work + map_work <= previous * 6,
                            "size={size}, signed={signed}, nested={nested_values}, work={work}, map={map_work}, previous={previous}"
                        );
                    }
                    previous = Some(work + map_work);
                }
            }
        }
    }
}

#[test]
fn selected_let_lookup_does_not_scan_other_lexical_values() {
    for size in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let state = ExecutionState::new();
        let selected =
            KernelTerm::variable(KernelType::Program(ProgramType::UInt64), Variable(992420));
        let mut values: crate::persistent::PersistentMap<
            crate::kernel::BindingName,
            crate::kernel::KernelTerm,
        > = crate::persistent::PersistentMap::default();
        for index in 0..size {
            values.insert(format!("other_{index}").into(), selected.clone());
        }
        values.insert("selected".into(), selected.clone());
        let scope = SpecScope {
            values: Some(&values),
            ..SpecScope::unbound(&state, None)
        };
        let shadow = KernelTerm::machine_word(MachineIntegerType::UInt64, 9);
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::persistent::measure_persistent_work(|| {
            for _ in 0..8 {
                assert_eq!(
                    evaluate(scope, &name("selected")).value,
                    SpecValue::Shared(selected.clone())
                );
                assert_eq!(
                    evaluate(scope, &bind("selected", word(9), name("selected")))
                        .value
                        .shared(),
                    Some(&shadow)
                );
            }
        });
        assert!(work < 1000, "size={size}, work={work}");
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn fold_binding_handoffs_keep_growing_accumulator_roots_without_exports() {
    let mut previous = None;
    for size in [8, 32, 128] {
        let _session = VerificationSession::enter();
        let state = ExecutionState::new();
        let atom = KernelTerm::variable(KernelType::Program(ProgramType::UInt64), Variable(992430));
        let mut root = atom.clone();
        for _ in 0..size {
            root = KernelTerm::machine_binary_shared(
                MachineIntegerType::UInt64,
                MachineBinaryOp::Add,
                [root, atom.clone()],
            );
        }
        let mut values = crate::persistent::PersistentMap::default();
        for index in 0..size {
            values.insert(format!("other_{index}").into(), atom.clone());
        }
        values.insert("seed".into(), root.clone());
        values.insert("v".into(), atom.clone());
        values.insert("i".into(), atom);
        let expression = SpecExpression::RangeFold {
            start: Box::new(SpecExpression::value(int32(0))),
            end: Box::new(SpecExpression::value(int32(2))),
            initial: Box::new(name("seed")),
            accumulator: "v".into(),
            item: "i".into(),
            body: Box::new(name("v")),
        };
        let scope = SpecScope {
            values: Some(&values),
            ..SpecScope::unbound(&state, None)
        };
        let exports = KernelTermExport::machine_export_count();
        let (path, work) =
            crate::instrumentation::measure_deterministic_work(|| evaluate(scope, &expression));
        assert_eq!(path.value.shared(), Some(&root));
        assert!(path.facts.is_empty() && path.obligations.is_empty());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        if let Some(previous) = previous {
            assert_eq!(work, previous, "fold handoff must not walk the accumulator");
        }
        previous = Some(work);
        assert_eq!(values.get(&BindingName::from("seed")), Some(&root));
    }
}

#[test]
fn fold_slot_identity_lookup_does_not_scan_other_bindings() {
    let mut work = Vec::new();
    for size in [16, 64, 256] {
        for _ in 0..size {
            let name = GeneratedBinderId::fresh().binding_name();
            spec_fold_bound_variable(&name, 0, 0);
        }
        let selected = GeneratedBinderId::fresh().binding_name();
        let expected = spec_fold_bound_variable(&selected, 1, 0);
        let (_, measured) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(spec_fold_bound_variable(&selected, 1, 0), expected);
        });
        work.push(measured);
    }
    assert!(
        work[0] > 0 && work.iter().all(|value| *value == work[0]),
        "{work:?}"
    );
}
