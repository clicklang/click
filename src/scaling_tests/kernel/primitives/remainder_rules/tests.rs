// Scaling tests of `src/kernel/primitives/remainder_rules.rs` (module `tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn uint64_small_remainder_requires_the_strict_full_width_guard() {
    let _session = crate::kernel::VerificationSession::enter();
    let n = uint64_var(Variable(120));
    let d = uint64_var(Variable(121));
    let input = binary(
        MachineIntegerType::UInt64,
        MachineBinaryOp::Remainder,
        n.clone(),
        d.clone(),
    );
    let guard = conditions::uint64_less_than(n.clone(), d.clone());
    for facts in [
        HashMap::new(),
        HashMap::from([(guard.clone(), false)]),
        HashMap::from([(conditions::uint64_less_equal(n.clone(), d.clone()), true)]),
        HashMap::from([(
            conditions::signed_less_than(int32_var(Variable(120)), int32_var(Variable(121))),
            true,
        )]),
    ] {
        assert_eq!(rewrite_remainder(&input, &facts), input);
    }
    let mut measured = Vec::new();
    for count in [0, 32, 128, 512] {
        let mut facts = HashMap::from([(guard.clone(), true)]);
        for i in 0..count {
            facts.insert(
                conditions::int32_equal(int32_var(Variable(2000 + i)), int32_literal(i as u32)),
                true,
            );
        }
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            rewrite_remainder(&input, &facts)
        });
        assert_eq!(result, n);
        measured.push(work);
    }
    assert!(
        measured.iter().all(|work| *work == measured[0]),
        "{measured:?}"
    );
    // The identity includes dividends above the signed high bit and
    // never treats a zero divisor or equality as the strict guard.
    for dividend in [0, 1, u32::MAX as u64, 1 << 63, u64::MAX - 1, u64::MAX] {
        for divisor in [0, 1, 4, (u32::MAX as u64) + 1, 1 << 63, u64::MAX] {
            if dividend < divisor {
                assert_eq!(dividend % divisor, dividend);
            }
        }
    }
}

#[test]
fn division_bound_lookup_ignores_unrelated_conditions() {
    let _session = crate::kernel::VerificationSession::enter();
    let n = int32_var(Variable(100));
    let d = int32_var(Variable(101));
    let goal = conditions::signed_less_equal(
        binary(MachineIntegerType::UInt32, MachineBinaryOp::Divide, n, d),
        int32_literal(65535),
    );
    let mut measured = Vec::new();
    for count in [0, 32, 128, 512] {
        let mut facts: HashMap<_, _> = goal
            .producer_view()
            .nonnegative_division_bound_guards()
            .unwrap()
            .into_iter()
            .map(|guard| (guard, true))
            .collect();
        for i in 0..count {
            facts.insert(
                conditions::int32_equal(int32_var(Variable(1000 + i)), int32_literal(i as u32)),
                true,
            );
        }
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            TermRewrite::for_decided_guards(&HashMap::new(), &facts).rewrite_written_field(&goal)
        });
        assert_eq!(result.operand_view().constant(), Some(true));
        measured.push(work);
    }
    assert!(
        measured.iter().all(|work| *work == measured[0]),
        "{measured:?}"
    );
}

#[test]
fn division_bound_probes_against_leaf_guards_skip_the_dividend() {
    let _session = crate::kernel::VerificationSession::enter();
    let bound = int32_literal(65535);
    for count in [0, 4, 16, 64] {
        let mut n = int32_var(Variable(100));
        for i in 0..count {
            n = binary(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                n,
                int32_var(Variable(1000 + i)),
            );
        }
        let goal = conditions::signed_less_equal(
            binary(
                MachineIntegerType::UInt32,
                MachineBinaryOp::Divide,
                n,
                int32_var(Variable(101)),
            ),
            bound.clone(),
        );
        // Force both probe directions independently of the map's random seed.
        for leaf in [int32_literal(0), int32_var(Variable(100))] {
            let guard = conditions::signed_less_equal(leaf, bound.clone());
            let (order, work) = crate::instrumentation::measure_deterministic_work(|| {
                (goal.cmp(&guard), guard.cmp(&goal))
            });
            assert_eq!(
                order,
                (std::cmp::Ordering::Greater, std::cmp::Ordering::Less)
            );
            assert_eq!(work, 0, "dividend with {count} additions");
        }
    }
}

#[test]
fn division_bound_work_scales_with_its_selected_expression() {
    let _session = crate::kernel::VerificationSession::enter();
    let mut measured = Vec::new();
    for count in [16, 32, 64, 128] {
        let mut n = int32_var(Variable(100));
        for i in 0..count {
            n = binary(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                n,
                int32_var(Variable(1000 + i)),
            );
        }
        let goal = conditions::signed_less_equal(
            binary(
                MachineIntegerType::UInt32,
                MachineBinaryOp::Divide,
                n,
                int32_var(Variable(101)),
            ),
            int32_literal(65535),
        );
        let facts: HashMap<_, _> = goal
            .producer_view()
            .nonnegative_division_bound_guards()
            .unwrap()
            .into_iter()
            .map(|guard| (guard, true))
            .collect();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            TermRewrite::for_decided_guards(&HashMap::new(), &facts).rewrite_written_field(&goal)
        });
        assert_eq!(result.operand_view().constant(), Some(true));
        measured.push(work);
    }
    assert!(
        measured.windows(2).all(|pair| pair[1] <= 3 * pair[0]),
        "{measured:?}"
    );
}

#[test]
fn remainder_guard_lookup_ignores_unrelated_conditions() {
    let mut measured = Vec::new();
    for count in [0, 32, 128, 512] {
        // Start with the same cold syntax caches at every context size.
        let _session = crate::kernel::VerificationSession::enter();
        let n = int32_var(Variable(100));
        let input = binary(
            MachineIntegerType::Int32,
            MachineBinaryOp::Remainder,
            binary(
                MachineIntegerType::Int32,
                MachineBinaryOp::Subtract,
                n.clone(),
                int32_literal(4),
            ),
            int32_literal(4),
        );
        let guard = conditions::signed_less_equal(int32_literal(4), n.clone());
        let mut facts = HashMap::from([(guard.clone(), true)]);
        for i in 0..count {
            facts.insert(
                conditions::int32_equal(int32_var(Variable(1000 + i)), int32_literal(i as u32)),
                true,
            );
        }
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            rewrite_remainder(&input, &facts)
        });
        assert_eq!(
            result,
            binary(
                MachineIntegerType::Int32,
                MachineBinaryOp::Remainder,
                n.clone(),
                int32_literal(4)
            )
        );
        measured.push(work);
    }
    assert!(
        measured.iter().all(|work| *work == measured[0]),
        "{measured:?}"
    );
}

#[test]
fn division_guards_retain_shared_prefixes_in_linear_work() {
    use crate::kernel::machine_integer::comparison::condition_for_operand_views;
    use crate::kernel::{
        KernelTerm, KernelTermExport, KernelType, MachineOperandView as V, ProgramType,
    };
    let samples = [16usize, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut n = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(990201));
        let d = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(990202));
        let zero = int32_literal(0);
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                n = KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Add,
                    [n.clone(), n.clone()],
                );
                let q = KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Divide,
                    [n.clone(), d.clone()],
                );
                for (relation, expected) in [
                    (CompareRelation::LessEqual, true),
                    (CompareRelation::LessThan, false),
                ] {
                    let query = condition_for_operand_views(
                        format,
                        relation,
                        [V::Shared(&zero), V::Shared(&q)],
                    );
                    assert_eq!(
                        query
                            .producer_view()
                            .nonnegative_division_bound_guards()
                            .is_some(),
                        expected
                    );
                }
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        (size, work)
    });
    for pair in samples.windows(2) {
        let [(small, sw), (large, lw)] = pair else {
            unreachable!()
        };
        assert!(lw * small <= sw * large * 2, "{samples:?}");
    }
}

#[test]
fn division_guard_casts_reuse_growing_composition_prefixes() {
    use crate::kernel::machine_integer::comparison::condition_for_operand_views;
    use crate::kernel::{
        KernelTerm, KernelTermExport, KernelType, MachineCastSpelling as Encoding,
        MachineOperandView as V, ProgramType,
    };
    let samples = [16usize, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let unsigned = MachineIntegerType::UInt32;
        let signed = MachineIntegerType::Int32;
        let mut n =
            KernelTerm::variable(KernelType::Program(ProgramType::UInt32), Variable(990211));
        let d = KernelTerm::variable(KernelType::Program(ProgramType::UInt32), Variable(990212));
        let zero = int32_literal(0);
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                n = KernelTerm::machine_cast_shared(
                    Encoding::Generic,
                    unsigned,
                    unsigned,
                    n.clone(),
                );
                let q = KernelTerm::machine_binary_shared(
                    unsigned,
                    MachineBinaryOp::Divide,
                    [n.clone(), d.clone()],
                );
                let q = KernelTerm::machine_cast_shared(Encoding::Generic, unsigned, signed, q);
                let query = condition_for_operand_views(
                    signed,
                    CompareRelation::LessEqual,
                    [V::Shared(&zero), V::Shared(&q)],
                );
                assert_eq!(
                    query
                        .producer_view()
                        .nonnegative_division_bound_guards()
                        .unwrap()
                        .len(),
                    2
                );
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        (size, work)
    });
    for pair in samples.windows(2) {
        let [(small, sw), (large, lw)] = pair else {
            unreachable!()
        };
        assert!(lw * small <= sw * large * 2, "{samples:?}");
    }
}
