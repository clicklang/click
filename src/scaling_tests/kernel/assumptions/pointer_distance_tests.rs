// Scaling tests of stated pointer distances, `defined(q - p)`, in
// `src/kernel/assumptions.rs`: deterministic work measured at several input
// sizes. Included into its `pointer_distance_scaling_tests` module; see
// "Scaling tests" in `docs/internals/testing.md`.

use super::*;

const SIZES: [u64; 4] = [8, 32, 128, 512];

fn pointer(variable: u64) -> Pointer {
    Pointer::new(
        Address::symbolic(Variable(variable)),
        ProgramType::UInt8.ptr(),
    )
}

fn distance(left: u64, right: u64) -> Proposition {
    crate::kernel::eval::pointer_distance_proposition(&pointer(left), &pointer(right))
}

/// The distance with the two consequences evaluation keeps beside it.
fn state_distance(context: PureFactContext, left: u64, right: u64) -> PureFactContext {
    [left, right].into_iter().fold(
        context.assume_proposition(distance(left, right)),
        |context, variable| {
            context.assume_proposition(Proposition::condition_is(
                crate::kernel::eval::pointer_object_is_null_condition(pointer(variable).address()),
                false,
            ))
        },
    )
}

fn equal(left: u64, right: u64) -> Proposition {
    let value = |variable| Term::ProgramValue(ProgramValue::Pointer(pointer(variable)).into());
    Proposition::Equal(value(left), value(right))
}

fn measure(context: &PureFactContext, goal: &Proposition, expected: bool) -> (usize, usize) {
    // The first lookup registers the pair; every later one is the hot path.
    // Both are measured together.
    let ((known, work), map_work) = crate::persistent::measure_persistent_work(|| {
        crate::instrumentation::measure_deterministic_work(|| context.contains_known(goal))
    });
    assert_eq!(known, expected);
    (work, map_work)
}

fn assert_flat(costs: &[(usize, usize)]) {
    eprintln!("pointer distance decision costs: {costs:?}");
    for pair in costs.windows(2) {
        assert!(pair[1].0 <= pair[0].0 * 2, "{costs:?}");
        assert!(pair[1].1 <= pair[0].1 * 2, "{costs:?}");
    }
}

/// Every pointer of one allocation has a stated distance from one `end`.
#[test]
fn distance_decision_ignores_other_distances_of_one_pointer() {
    let costs = SIZES.map(|size| {
        let mut context = PureFactContext::new();
        for index in 0..size {
            context = state_distance(context, 90_000, 91_000 + index);
        }
        context = state_distance(context, 90_000, 90_001).assume_proposition(equal(90_002, 90_001));
        measure(&context, &distance(90_000, 90_002), true)
    });
    assert_flat(&costs);
}

/// Two pointers of one allocation whose own distance nobody stated.
#[test]
fn unstated_distance_is_refused_without_a_scan() {
    let costs = SIZES.map(|size| {
        let mut context = PureFactContext::new();
        for index in 0..size {
            context = state_distance(context, 90_000, 91_000 + index);
        }
        measure(&context, &distance(91_000, 91_001), false)
    });
    assert_flat(&costs);
}

/// Both pointers have many equal spellings.
#[test]
fn distance_decision_ignores_the_size_of_the_alias_classes() {
    let costs = SIZES.map(|size| {
        let mut context = state_distance(PureFactContext::new(), 90_000, 90_001);
        for index in 0..size {
            context = context
                .assume_proposition(equal(91_000 + index, 90_000))
                .assume_proposition(equal(92_000 + index, 90_001));
        }
        let forward = measure(&context, &distance(91_000, 92_000), true);
        measure(&context, &distance(92_000, 91_000), false);
        forward
    });
    assert_flat(&costs);
}

/// Two offsets from one origin each fit, but their difference need not.
#[test]
fn offsets_that_fit_separately_do_not_bound_their_distance() {
    let displaced = |variable: u64, bytes: i64| {
        let pointer = pointer(variable);
        let address = pointer
            .address()
            .with_offset(AddressOffset::constant(bytes));
        pointer.with_address(address)
    };
    let fits = |bytes: i64| {
        let origin = 90_000;
        let same = |left: &Pointer, right: &Pointer| {
            crate::kernel::eval::same_allocation_proposition(left, right)
        };
        let (left, right) = (displaced(origin, bytes), displaced(origin, -bytes));
        let context = PureFactContext::new().assume_proposition(same(&left, &right));
        context.contains_known(&crate::kernel::eval::pointer_distance_proposition(
            &left, &right,
        ))
    };
    assert!(fits(1 << 61));
    assert!(!fits(1 << 62));
}

/// The remainder of a distance is read from the one statement about its pair.
#[test]
fn whole_element_reading_ignores_other_distances() {
    let wide = |variable: u64| {
        Pointer::new(
            Address::symbolic(Variable(variable)),
            ProgramType::Int32.ptr(),
        )
    };
    let stated = |left: u64, right: u64| {
        crate::kernel::eval::pointer_distance_proposition(&wide(left), &wide(right))
    };
    let whole = |left: u64, right: u64, width: u32| {
        Proposition::condition_is(
            crate::kernel::eval::whole_element_distance(
                wide(left).address(),
                wide(right).address(),
                width,
            ),
            true,
        )
    };
    let costs = SIZES.map(|size| {
        let mut context = PureFactContext::new();
        for index in 0..size {
            context = context.assume_proposition(stated(90_000, 91_000 + index));
        }
        // Another pair, another width and a byte distance do not give it.
        for (goal, context) in [
            (whole(91_000, 91_001, 4), context.clone()),
            (whole(90_000, 91_000, 8), context.clone()),
            (
                whole(90_000, 90_001, 4),
                context.clone().assume_proposition(distance(90_000, 90_001)),
            ),
        ] {
            assert!(!context.contains_known(&goal));
        }
        let Proposition::ConditionIs(remainder, true) = whole(90_000, 91_000, 4) else {
            unreachable!("a whole distance is a condition")
        };
        assert_eq!(context.decide(&remainder), Some(true));
        measure(&context, &whole(90_000, 91_000, 4), true)
    });
    assert_flat(&costs);
}
