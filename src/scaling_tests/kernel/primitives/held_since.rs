// Scaling tests of `src/kernel/primitives/held_since.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::primitives::{
    Address, AlgebraicValue, InstanceId, IntegerTerm, ResourceFieldSchema, ResourceFieldType,
    ResourceInstance, SymbolicMemory, Variable,
};
use crate::kernel::proof::PureFactStore;
use crate::kernel::test_terms as t;
use crate::kernel::{Proposition, PureFactContext};

const SIZES: [u64; 4] = [16, 64, 256, 1024];

fn folded(index: u64) -> Resource {
    Resource::Composite {
        name: format!("folded_{index:05}"),
        arguments: Vec::<crate::kernel::AlgebraicValue>::new().into(),
    }
}

fn folded_with_a_field(index: u64) -> Resource {
    Resource::Instance(
        ResourceInstance::new(
            InstanceId::from_variable(Variable(950_000 + index)),
            format!("folded_{index:05}"),
            Vec::<crate::kernel::AlgebraicValue>::new().into(),
            ResourceFieldSchema::new(vec![("tag".into(), ResourceFieldType::Integer)]).unwrap(),
            vec![AlgebraicValue::Integer(IntegerTerm::Variable(Variable(
                970_000 + index,
            )))]
            .into(),
        )
        .unwrap(),
    )
}

fn holding(folded: fn(u64) -> Resource, count: u64) -> ExecutionState {
    ExecutionState::new()
        .with_memory(SymbolicMemory::new())
        .with_resource_context(
            ResourceContext::new()
                .unchecked_with_facts((0..count).map(|index| ResourceFact::own(folded(index)))),
        )
}

/// One step that writes a cell no held resource owns.
fn write(state: &ExecutionState, index: u64) -> ExecutionState {
    let mut after = state.clone().with_memory(state.memory().clone().store(
        Address::symbolic(Variable(910_000 + index)),
        t::int32_literal_value(1),
    ));
    after.continue_held_since(state);
    after
}

/// A lookup or tree path may grow by one probe per doubling, and nothing by
/// the inputs themselves.
fn assert_logarithmic(what: &str, samples: &[usize]) {
    assert!(samples.iter().all(|work| *work > 0), "{what}: {samples:?}");
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 24),
        "{what} visited unrelated inputs: {samples:?}"
    );
}

#[test]
fn a_write_and_a_description_visit_no_other_resource_or_earlier_write() {
    for folded in [folded, folded_with_a_field] {
        check_writes_and_descriptions(folded);
    }
}

fn check_writes_and_descriptions(folded: fn(u64) -> Resource) {
    let _session = crate::kernel::VerificationSession::enter();
    let (mut writes, mut refolds, mut lookups) = (Vec::new(), Vec::new(), Vec::new());
    for size in SIZES {
        let start = holding(folded, size);
        let first = start.description().moment_of(&folded(1), true);
        let mut state = start;
        for index in 0..size {
            state = write(&state, index);
        }
        let mut after = write(&state, size);
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            after.continue_held_since(&state)
        });
        // A step that changes nothing held has nothing to visit; the lookup
        // below is what shows the record is live.
        writes.push(work + 1);
        let (moment, work) = crate::instrumentation::measure_deterministic_work(|| {
            after.description().moment_of(&folded(1), true)
        });
        assert_eq!(moment, first);
        assert_ne!(after.description().moment_of(&folded(1), false), first);
        lookups.push(work);
        // One resource given up and produced again starts at its new state.
        let changed = after.clone().with_resource_context(
            after
                .resources()
                .clone()
                .without_fact(&ResourceFact::own(folded(2)), &PureFactContext::new())
                .unwrap(),
        );
        let given_up = write(&changed, size + 1);
        let returned = given_up.clone().with_resource_context(
            given_up
                .resources()
                .clone()
                .unchecked_with_facts([ResourceFact::own(folded(2))]),
        );
        let mut next = returned.clone().with_memory(state.memory().clone().store(
            Address::symbolic(Variable(920_000)),
            t::int32_literal_value(2),
        ));
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            next.continue_held_since(&returned)
        });
        refolds.push(work);
        let described = next.description();
        assert_eq!(described.moment_of(&folded(1), true), first);
        assert_eq!(
            described.moment_of(&folded(2), true).memory,
            intern_memory_ref(given_up.memory())
        );
    }
    assert_logarithmic("a write", &writes);
    assert_logarithmic("a refold", &refolds);
    assert_logarithmic("a description", &lookups);
}

#[test]
fn loop_entry_and_a_join_visit_only_what_changed() {
    for folded in [folded, folded_with_a_field] {
        check_loop_entry_and_joins(folded);
    }
}

fn check_loop_entry_and_joins(folded: fn(u64) -> Resource) {
    let _session = crate::kernel::VerificationSession::enter();
    let (mut loops, mut joins, mut interfaces) = (Vec::new(), Vec::new(), Vec::new());
    for size in SIZES {
        let entry = write(&holding(folded, size), 0);
        let first = holding(folded, size)
            .description()
            .moment_of(&folded(1), true);
        let withheld = entry
            .resources()
            .clone()
            .without_fact(&ResourceFact::own(folded(2)), &PureFactContext::new())
            .unwrap();
        let mut top = entry.clone().with_memory(entry.memory().clone().store(
            Address::symbolic(Variable(930_000)),
            t::int32_literal_value(3),
        ));
        let mut body = top.clone().with_resource_context(
            ResourceContext::new().unchecked_with_facts([ResourceFact::own(folded(2))]),
        );
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            ExecutionState::enter_loop_held_since(
                &entry,
                &mut top,
                &mut body,
                Some(&withheld),
                true,
            )
        });
        loops.push(work);
        for state in [&top, &body] {
            let described = state.description();
            assert_eq!(described.moment_of(&folded(1), true).memory, first.memory);
            assert_eq!(
                described.moment_of(&folded(2), true).memory,
                intern_memory_ref(top.memory())
            );
        }

        let refolded = |state: &ExecutionState| {
            let opened = state.clone().with_resource_context(withheld.clone());
            let written = write(&opened, 1);
            let resources = written
                .resources()
                .clone()
                .unchecked_with_facts([ResourceFact::own(folded(2))]);
            written.with_resource_context(resources)
        };
        let (left, right) = (refolded(&entry), write(&entry, 2));
        for (left, right) in [(&left, &right), (&right, &left)] {
            let mut joined = left.clone().with_memory(entry.memory().clone().store(
                Address::symbolic(Variable(940_000)),
                t::int32_literal_value(4),
            ));
            let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                joined.join_held_since(&[left, right])
            });
            joins.push(work);
            let described = joined.description();
            assert_eq!(described.moment_of(&folded(1), true).memory, first.memory);
            assert_eq!(
                described.moment_of(&folded(2), true).memory,
                intern_memory_ref(joined.memory())
            );

            // An interface join installs what the state holds after joining.
            let mut interface = joined.clone().with_resource_context(ResourceContext::new());
            let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                interface.join_held_since(&[left, right])
            });
            let interface = interface.with_resource_context(left.resources().clone());
            let mut next = write(&interface, 3);
            let ((), step) = crate::instrumentation::measure_deterministic_work(|| {
                next.continue_held_since(&interface)
            });
            interfaces.push(work + step);
            let described = next.description();
            assert_eq!(described.moment_of(&folded(1), true).memory, first.memory);
            assert_eq!(
                described.moment_of(&folded(2), true).memory,
                intern_memory_ref(interface.memory())
            );
        }
    }
    assert_logarithmic("a loop entry", &loops);
    for (what, samples) in [("a join", joins), ("an interface join", interfaces)] {
        let (left, right): (Vec<_>, Vec<_>) =
            samples.chunks(2).map(|pair| (pair[0], pair[1])).unzip();
        assert_logarithmic(what, &left);
        assert_logarithmic(what, &right);
    }
}

/// A write starts an open member again, since it may have reached the exposed
/// body, and visits no resource held beside it.
#[test]
fn a_write_in_an_open_body_restarts_only_the_open_member() {
    let _session = crate::kernel::VerificationSession::enter();
    let samples = SIZES.map(|size| {
        let closed = holding(folded, size);
        let Resource::Composite { name, arguments } = folded(1) else {
            unreachable!()
        };
        let open = closed
            .clone()
            .open_population_body(name, arguments, &closed, &PureFactContext::new())
            .unwrap();
        let since =
            |state: &ExecutionState, index| state.description().moment_of(&folded(index), true);
        let (after, work) =
            crate::instrumentation::measure_deterministic_work(|| write(&open, size));
        assert_ne!(since(&after, 1), since(&open, 1));
        assert_eq!(since(&after, 2), since(&open, 2));
        work
    });
    assert_logarithmic("a write in an open body", &samples);
}

/// A `with` scope costs what it opens and closes. The member it opened starts
/// again after a write inside, and every other resource stays as it was.
#[test]
fn a_scope_restarts_only_the_member_it_opened() {
    let _session = crate::kernel::VerificationSession::enter();
    let name = |index: u64| format!("folded_{index:05}");
    let no_arguments = || Vec::<crate::kernel::AlgebraicValue>::new().into();
    let open = |state: &ExecutionState, index| {
        state
            .clone()
            .open_population_body(name(index), no_arguments(), state, &PureFactContext::new())
            .unwrap()
    };
    let close = |state: &ExecutionState, index| {
        state
            .clone()
            .close_population_body(name(index), no_arguments(), state, &[], &[])
            .unwrap()
    };
    let (mut opens, mut writes, mut closes) = (Vec::new(), Vec::new(), Vec::new());
    for size in SIZES {
        let mut start = write(&holding(folded, size), 0);
        // Outer scopes that stay open are not revisited by an inner one.
        for index in 3..3 + size / 8 {
            start = open(&start, index);
        }
        let start = write(&start, 1);
        let first = start.description().moment_of(&folded(1), true);
        let opened_state = open(&start, 2);
        let mut opened = write(&opened_state, 2);
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            opened.continue_held_since(&opened_state)
        });
        opens.push(work);
        let described = opened.description();
        assert_eq!(described.moment_of(&folded(1), true), first);
        // While its body is open the member covers what memory now says.
        assert_eq!(
            described.moment_of(&folded(2), true).memory,
            intern_memory_ref(opened.memory())
        );
        let mut later = write(&opened, 3);
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            later.continue_held_since(&opened)
        });
        writes.push(work + 1);
        assert_eq!(
            later.description().moment_of(&folded(2), true).memory,
            intern_memory_ref(later.memory())
        );
        let closed = close(&later, 2);
        let mut after = write(&closed, 4);
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            after.continue_held_since(&closed)
        });
        closes.push(work);
        let described = after.description();
        assert_eq!(described.moment_of(&folded(1), true), first);
        assert_eq!(
            described.moment_of(&folded(2), true).memory,
            intern_memory_ref(closed.memory())
        );
        // A scope that closes with memory unchanged is no new state.
        let unchanged = write(&close(&open(&start, 2), 2), 5);
        assert_eq!(unchanged.description().moment_of(&folded(2), true), first);
    }
    assert_logarithmic("an opening", &opens);
    assert_logarithmic("a write inside a scope", &writes);
    assert_logarithmic("a closing", &closes);
}

/// Opens `folded(1)` of `closed` over `pieces` cells of its own, writes, and
/// closes it by giving `returned` back. The work is the close's.
fn write_in_open_body(
    closed: &ExecutionState,
    pieces: &[ResourceFact],
    returned: &[ResourceFact],
) -> (ExecutionState, usize) {
    let Resource::Composite { name, arguments } = folded(1) else {
        unreachable!()
    };
    let exposed = closed
        .resources()
        .clone()
        .unchecked_with_facts(pieces.iter().cloned());
    let open = closed
        .clone()
        .with_resource_context(exposed)
        .open_population_body(
            name.clone(),
            arguments.clone(),
            closed,
            &PureFactContext::new(),
        )
        .unwrap();
    let mut before = write(&open, 0);
    let added = returned.iter().filter(|fact| !pieces.contains(fact));
    let more = before
        .resources()
        .clone()
        .unchecked_with_facts(added.cloned());
    before = before.with_resource_context(more);
    let left = returned
        .iter()
        .fold(before.resources().clone(), |left, fact| {
            left.without_fact_incrementally(fact, &PureFactContext::new())
                .unwrap()
        });
    let after = before.clone().with_resource_context(left);
    crate::instrumentation::measure_deterministic_work(|| {
        after
            .close_population_body(name, arguments, &before, returned, &[])
            .unwrap()
    })
}

/// A closed member that got back what its opening exposed covers what it did,
/// and one that got other cells back does not. The close visits its pieces and
/// nothing held beside them.
#[test]
fn closing_a_body_compares_its_own_pieces_only() {
    let _session = crate::kernel::VerificationSession::enter();
    let cell = |index: u64| {
        ResourceFact::own_memory(t::int32_literal_range(
            Address::symbolic(Variable(920_000 + index)),
            0,
            1,
        ))
    };
    let since = |state: &ExecutionState| state.description().moment_of(&folded(1), true);
    let close = |beside: u64, pieces: u64| {
        let closed = holding(folded, beside);
        let pieces = (0..pieces).map(cell).collect::<Vec<_>>();
        let (same, work) = write_in_open_body(&closed, &pieces, &pieces);
        assert_eq!(since(&same), since(&closed));
        let mut moved = pieces.clone();
        *moved.last_mut().unwrap() = cell(5_000);
        let (moved, _) = write_in_open_body(&closed, &pieces, &moved);
        assert_ne!(since(&moved), since(&closed));
        work
    };
    assert_logarithmic("closing a body", &SIZES.map(|beside| close(beside, 4)));
    let samples = [4, 16, 64, 256].map(|pieces| close(16, pieces));
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] * 5),
        "closing a body must be near linear in its pieces: {samples:?}"
    );
}

/// A held resource still contains a part of it after a write elsewhere, and
/// not once its own body was written, even when it got the same pieces back.
/// Neither answer visits another resource.
#[test]
fn a_part_of_a_held_resource_is_followed_until_its_body_is_written() {
    let _session = crate::kernel::VerificationSession::enter();
    let part = folded(900_000);
    let contained = |state: &ExecutionState| {
        let described = state.description();
        let named =
            |resource: &Resource| resource.with_moment(Some(described.moment_of(resource, true)));
        Proposition::ResourceContains {
            parent: Box::new(named(&folded(1))),
            child: Box::new(named(&part)),
        }
    };
    let own = ResourceFact::own_memory(t::int32_literal_range(
        Address::symbolic(Variable(930_000)),
        0,
        1,
    ));
    let (mut kept, mut lost) = (Vec::new(), Vec::new());
    for beside in SIZES {
        let held = holding(folded, beside);
        let facts = PureFactStore::default().with_fact(contained(&held));
        let measure = |state: &ExecutionState, expected: bool| {
            let goal = contained(state);
            assert!(!facts.contains(&goal));
            let (carried, work) = crate::instrumentation::measure_deterministic_work(|| {
                facts.with_containments_in_held_owners(&goal, state)
            });
            assert_eq!(carried.contains(&goal), expected);
            work
        };
        kept.push(measure(&write(&held, 0), true));
        let pieces = std::slice::from_ref(&own);
        let (reopened, _) = write_in_open_body(&held, pieces, pieces);
        lost.push(measure(&reopened, false));
    }
    assert_logarithmic("following a part", &kept);
    assert_logarithmic("refusing a part", &lost);
}

/// A description made in the current memory is restated as since when its
/// resource has been held, without visiting another resource.
#[test]
fn a_rewritten_description_is_restated_without_reading_other_resources() {
    let _session = crate::kernel::VerificationSession::enter();
    let samples = SIZES.map(|beside| {
        let held = holding(folded, beside);
        let state = write(&held, 0).description();
        let now = folded(1).with_moment(Some(ResourceMoment {
            while_held: true,
            ..state.moment_of(&folded(beside + 1), true)
        }));
        let since_entry = folded(1).with_moment(Some(state.moment_of(&folded(1), true)));
        assert_ne!(now, since_entry);
        let (restated, work) =
            crate::instrumentation::measure_deterministic_work(|| now.restated_in(&state));
        assert_eq!(restated, since_entry);
        work
    });
    assert_logarithmic("restating a description", &samples);
}
