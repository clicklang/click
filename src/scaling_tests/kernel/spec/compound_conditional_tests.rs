// Scaling tests for compound scalar guards in src/kernel/spec.rs.
use super::*;

#[test]
fn compound_guard_construction_and_retained_output_scale_linearly() {
    let mut previous = None;
    let mut unit_cost = None;
    for size in [16, 64, 256, 1024] {
        let mut guard = Proposition::condition_is(
            crate::kernel::StoredConditionTerm::variable(Variable(1)),
            true,
        );
        for index in 1..size {
            guard = Proposition::Or(
                Box::new(guard),
                Box::new(Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::variable(Variable(index + 1)),
                    true,
                )),
            );
        }
        let yes = SpecValue::Shared(KernelTerm::int32_literal(7));
        let no = SpecValue::Shared(KernelTerm::int32_literal(9));
        let exports = KernelTermExport::machine_export_count();
        let (value, work) = crate::instrumentation::measure_deterministic_work(|| {
            SpecValue::conditional(&guard, &yes, &no, true)
                .unwrap()
                .unwrap()
        });
        assert!(matches!(
            value.shared().unwrap().node(),
            KernelTermNode::If { .. }
        ));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        // Constructing shared word equalities does bounded work per operand.
        // Leave room for that bookkeeping as the representation evolves.
        assert!(work <= 8 * size as usize, "size={size} work={work}");
        let exports = KernelTermExport::machine_export_count();
        let (value, work) =
            crate::instrumentation::measure_deterministic_work(|| conditional_guard(&guard));
        assert!(value.unwrap().0.root().is_some());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(work <= 32 * size as usize, "size={size} work={work}");
        if let Some((last_size, last_work)) = previous {
            let added = (size - last_size) as usize;
            let cost = *unit_cost.get_or_insert((work - last_work) / added);
            assert_eq!(work - last_work, added * cost, "size={size}");
        }
        previous = Some((size, work));
    }
}

#[test]
fn recognizing_a_single_condition_does_not_visit_the_operand_tree() {
    let _session = crate::kernel::VerificationSession::enter();
    let yes = KernelTerm::boolean_literal(true);
    let no = KernelTerm::boolean_literal(false);
    let mut previous_work = None;
    for size in [8, 32, 128, 512] {
        let mut root = KernelTerm::variable(KernelType::Bool, Variable(10997351));
        for _ in 0..size {
            root = KernelTerm::boolean_if_raw([root, yes.clone(), no.clone()]);
        }
        let claim = Proposition::Not(Box::new(Proposition::condition_is(
            StoredConditionTerm::from_root(root.clone()).unwrap(),
            true,
        )));
        let (recognized, work) = crate::instrumentation::measure_deterministic_work(|| {
            is_single_normalization_condition(&claim)
        });
        assert!(recognized);
        assert!(!root.has_cached_native_argument());
        if let Some(previous) = previous_work {
            assert_eq!(work, previous);
        }
        previous_work = Some(work);
    }
}

/// A compound guard is settled part by part, each part once: deciding a
/// deep `and` chain, a wide balanced `or` tree, or a mix costs the same
/// work for each part it adds, however the parts nest. Every part here is
/// undecided as written, the costliest case, until a last `false` part
/// settles an `and` chain.
#[test]
fn compound_guard_values_settle_each_part_once() {
    let _session = crate::kernel::VerificationSession::enter();
    let leaf = |index: u32| {
        Proposition::condition_is(
            crate::kernel::StoredConditionTerm::variable(Variable(u64::from(index) + 1)),
            true,
        )
    };
    let falsehood = Proposition::condition_is(
        StoredConditionTerm::from_root(KernelTerm::boolean_literal(false)).unwrap(),
        true,
    );
    // A left-nested chain of `size` parts under one connective.
    let chain = |size: u32, last: Proposition, or: bool| {
        let mut guard = leaf(0);
        for index in 1..size {
            let part = if index + 1 == size {
                last.clone()
            } else {
                leaf(index)
            };
            guard = if or {
                Proposition::Or(Box::new(guard), Box::new(part))
            } else {
                Proposition::And(Box::new(guard), Box::new(part))
            };
        }
        guard
    };
    // A balanced tree of `size` negated parts, alternating `or` and `and`
    // by depth.
    fn balanced(
        low: u32,
        high: u32,
        depth: u32,
        leaf: &impl Fn(u32) -> Proposition,
    ) -> Proposition {
        if high - low == 1 {
            return Proposition::Not(Box::new(leaf(low)));
        }
        let middle = low + (high - low) / 2;
        let left = Box::new(balanced(low, middle, depth + 1, leaf));
        let right = Box::new(balanced(middle, high, depth + 1, leaf));
        if depth.is_multiple_of(2) {
            Proposition::Or(left, right)
        } else {
            Proposition::And(left, right)
        }
    }
    let shapes: [(&str, Box<dyn Fn(u32) -> (Proposition, Option<bool>)>); 4] = [
        (
            "deep and",
            Box::new(|size| (chain(size, leaf(size), false), None)),
        ),
        (
            "deep or",
            Box::new(|size| (chain(size, leaf(size), true), None)),
        ),
        (
            "deep and ending false",
            Box::new(|size| (chain(size, falsehood.clone(), false), Some(false))),
        ),
        ("wide", Box::new(|size| (balanced(0, size, 0, &leaf), None))),
    ];
    for (shape, build) in &shapes {
        let mut previous: Option<(u32, usize)> = None;
        let mut unit_cost = None;
        for size in [16, 64, 256, 1024] {
            let (guard, expected) = build(size);
            let (value, work) = crate::instrumentation::measure_deterministic_work(|| {
                constant_spec_condition_value(&guard)
            });
            assert_eq!(value, expected, "{shape} size={size}");
            if let Some((last_size, last_work)) = previous {
                let added = (size - last_size) as usize;
                let cost = *unit_cost.get_or_insert((work - last_work) / added);
                assert_eq!(work - last_work, added * cost, "{shape} size={size}");
            }
            previous = Some((size, work));
        }
    }
}
