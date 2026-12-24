// Scaling tests of `src/kernel/functions.rs` (module `counted_membership_framing_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::test_terms::{int32_var, scale_int32_root};

#[test]
fn independent_body_expansion_indexes_definitions_and_walks_depth_once() {
    let pointer = Address::new("counter".into(), AddressOffset::constant(0));
    let assumptions = PureFactContext::new();
    let memory = SymbolicMemory::new().with_block("counter", 4);
    let at = ProgramPoint::starting_at(&memory);
    let ordinary = |name: String, next: Option<String>| {
        CompositeResourceDefinition::new(
            name,
            vec![program_parameter("p", ProgramType::Int32.ptr())],
            None,
            false,
            next.into_iter()
                .map(|next| {
                    ResourceSpec::composite(
                        ResourceAccessMode::Own,
                        next,
                        vec![crate::kernel::program_expression::variable("p")],
                        vec![ProgramType::Int32.ptr()],
                    )
                })
                .collect(),
            vec![],
        )
    };
    let population = || {
        CompositeResourceDefinition::authority_control(
            "z-count",
            vec![program_parameter("p", ProgramType::Int32.ptr())],
            None,
            vec![ResourceSpec::owned_memory(MemorySegment::new(
                crate::kernel::program_expression::variable("p"),
                crate::kernel::program_expression::int32_literal(0),
                crate::kernel::program_expression::int32_literal(1),
            ))],
            vec![],
        )
    };
    let root = |name: &str| {
        ResourceContext::new().unchecked_with_fact(ResourceFact::own_composite(
            name.into(),
            vec![crate::kernel::test_terms::int32_pointer(pointer.clone())],
        ))
    };
    let mut depth_samples = Vec::new();
    for depth in [16, 32, 64] {
        let mut definitions = (0..depth)
            .map(|index| {
                ordinary(
                    format!("wrapper-{index:04}"),
                    Some(if index + 1 == depth {
                        "z-count".into()
                    } else {
                        format!("wrapper-{:04}", index + 1)
                    }),
                )
            })
            .collect::<Vec<_>>();
        definitions.push(population());
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let expanded = expand_composites_for_frame(
                &root("wrapper-0000"),
                &definitions,
                Some(&at),
                &assumptions,
            )
            .unwrap();
            assert!(owned_memory_ranges_of(&expanded).is_empty());
            assert_eq!(expanded.facts().len(), 1);
        });
        depth_samples.push(work);
    }
    assert!(
        depth_samples[2] <= depth_samples[0] * 7 + 128,
        "nested expansion rescans its ancestors: {depth_samples:?}"
    );
    let mut frame_samples = Vec::new();
    for size in [16, 64, 256] {
        let mut definitions = (0..size)
            .map(|index| ordinary(format!("unrelated-{index:04}"), None))
            .collect::<Vec<_>>();
        definitions.push(population());
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let expanded = expand_composites_for_frame(
                &root("z-count"),
                &definitions,
                Some(&at),
                &assumptions,
            )
            .unwrap();
            assert!(owned_memory_ranges_of(&expanded).is_empty());
        });
        frame_samples.push(work);
    }
    for pair in frame_samples.windows(2) {
        assert!(
            pair[1] <= pair[0] * 2 + 16,
            "selected body scans unrelated definitions: {frame_samples:?}"
        );
    }
}

/// A call keeps the memory of every held argument-direct composite without
/// opening one: recording the kept memory costs the same beside 16, 64 or
/// 256 of them, and a question about one composite's cell opens only it.
#[test]
fn a_call_keeps_argument_direct_composites_in_work_independent_of_their_number() {
    let mut recording = Vec::new();
    let mut asking = Vec::new();
    for size in [16u64, 64, 256] {
        let _session = VerificationSession::enter();
        let object = |index: u64| Address::symbolic(Variable(782_000 + index));
        let residual = (0..size).fold(ResourceContext::new(), |residual, index| {
            residual.unchecked_with_fact(ResourceFact::own_composite(
                "boxed".into(),
                vec![crate::kernel::test_terms::int32_pointer(object(index))],
            ))
        });
        let memory = SymbolicMemory::new();
        let assumptions = PureFactContext::new();
        let written = crate::kernel::test_terms::int32_literal_range(object(size + 1), 0, 1);
        let (after, work) = crate::instrumentation::measure_deterministic_work(|| {
            let kept = call_kept_ownership(&residual, &[boxed_definition()].into(), &assumptions);
            memory.with_call_memory_havoc(Variable(782_900), &[written], &assumptions, Some(&kept))
        });
        recording.push(work);
        let recorded = CallKeptRanges::recorded_on(&after).expect("kept memory is recorded");
        let (kept, work) = crate::instrumentation::measure_deterministic_work(|| {
            recorded.holds_access(&object(size / 2), 4, &assumptions)
        });
        assert!(kept, "size {size}");
        asking.push(work);
    }
    for (name, work) in [("recording", &recording), ("asking", &asking)] {
        assert!(
            work.windows(2).all(|pair| pair[1] <= pair[0] + 8),
            "{name} kept memory grows with the held composites: {work:?}"
        );
    }
}

#[test]
fn kept_call_reads_do_not_scan_same_block_owners_or_aliases() {
    let samples = [4u64, 16, 64, 256].map(|size| {
        let _session = VerificationSession::enter();
        let argument = |index| {
            Address::new(
                AddressBase::ExternalArgument,
                scale_int32_root(int32_var(Variable(784_000 + index)), 4),
            )
        };
        let residual = (0..size).fold(ResourceContext::new(), |residual, index| {
            residual.unchecked_with_fact(ResourceFact::own_composite(
                "boxed".into(),
                vec![crate::kernel::test_terms::int32_pointer(argument(index))],
            ))
        });
        let missing = argument(1_000);
        let hit = argument(0);
        let assumptions = (0..size).fold(PureFactContext::new(), |facts, index| {
            facts.assume_condition_field(
                StoredConditionTerm::address_equal(
                    &hit.clone(),
                    &Address::symbolic(Variable(786_000 + index)),
                ),
                true,
            )
        });
        let written = crate::kernel::test_terms::int32_literal_range(argument(1_001), 0, 1);
        let kept = call_kept_ownership(&residual, &[boxed_definition()].into(), &assumptions);
        let after = SymbolicMemory::new().with_call_memory_havoc(
            Variable(787_000),
            &[written],
            &assumptions,
            Some(&kept),
        );
        let frame = CallKeptRanges::recorded_on(&after).expect("folded owner frame");
        let (held, hit_work) = crate::instrumentation::measure_deterministic_work(|| {
            frame.holds_access(&hit, 4, &assumptions)
        });
        let (absent, miss_work) = crate::instrumentation::measure_deterministic_work(|| {
            frame.holds_access(&missing, 4, &assumptions)
        });
        assert!(held && !absent, "{size} owners: hit={held}, miss={absent}");
        (hit_work, miss_work)
    });
    eprintln!("kept call read work (hit, miss): {samples:?}");
    assert!(
        samples
            .iter()
            .all(|(hit, miss)| *hit <= samples[0].0 + 8 && *miss <= samples[0].1 + 8),
        "kept call read work grew with the frame: {samples:?}"
    );
}

/// The callee borrowed a flat cell. Unchanged caller composites cannot own
/// that same cell, even when their symbolic arguments share its block.
#[test]
fn a_transferred_flat_cell_does_not_open_unrelated_kept_composites() {
    let mut samples = Vec::new();
    let mut recording = Vec::new();
    for size in [2u64, 4, 8, 16] {
        let _session = VerificationSession::enter();
        let object = |index: u64| {
            Address::new(
                AddressBase::ExternalArgument,
                scale_int32_root(int32_var(Variable(783_000 + index)), 4),
            )
        };
        let residual = (0..size).fold(ResourceContext::new(), |resources, index| {
            resources.unchecked_with_fact(ResourceFact::own_composite(
                "boxed".into(),
                vec![crate::kernel::test_terms::int32_pointer(object(index))],
            ))
        });
        let cell = object(size + 1);
        let written = crate::kernel::test_terms::int32_literal_range(cell.clone(), 0, 1);
        let original = residual
            .clone()
            .unchecked_with_fact(ResourceFact::own_memory(written.clone()));
        let memory = SymbolicMemory::new();
        let assumptions = PureFactContext::new();
        let state = ExecutionState::new()
            .with_memory(memory.clone())
            .with_resource_context(original);
        let (after, work) = crate::instrumentation::measure_deterministic_work(|| {
            let kept = call_kept_ownership(&residual, &[boxed_definition()].into(), &assumptions)
                .with_caller_before_transfer(state.resources());
            memory.with_call_memory_havoc(Variable(783_900), &[written], &assumptions, Some(&kept))
        });
        recording.push(work);
        let recorded = CallKeptRanges::recorded_on(&after).unwrap();
        let (held, work) = crate::instrumentation::measure_deterministic_work(|| {
            recorded.holds_access(&cell, 4, &assumptions)
        });
        assert!(!held);
        samples.push(work);
    }
    assert!(
        recording.iter().all(|work| *work <= recording[0] + 128),
        "recording a caller frame scans unrelated composites: {recording:?}"
    );
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 128),
        "unrelated caller composites are opened for a transferred flat cell: {samples:?}"
    );
}

#[test]
fn call_frame_preparation_ignores_unrelated_retained_instances() {
    let samples = [4_u64, 16, 64].map(|size| {
        let _session = VerificationSession::enter();
        let schema = ResourceFieldSchema::new(vec![(
            "tag".into(),
            ResourceFieldType::Program(ProgramType::Int32),
        )])
        .unwrap();
        let residual = (0..size).fold(ResourceContext::new(), |resources, index| {
            resources.unchecked_with_fact(ResourceFact::own(Resource::Instance(
                ResourceInstance::new(
                    InstanceId::from_variable(Variable(8_600_000 + index)),
                    "boxed".into(),
                    vec![
                        crate::kernel::test_terms::int32_pointer(Address::symbolic(Variable(
                            8_610_000 + index,
                        )))
                        .into(),
                    ]
                    .into(),
                    schema.clone(),
                    vec![int32(0).into()].into(),
                )
                .unwrap(),
            )))
        });
        let assumptions = PureFactContext::new();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let _fast = crate::kernel::search::FastOperationScope::enter(
                "call frame retaining opaque instances",
            );
            call_kept_ownership(
                &residual,
                &[boxed_definition().with_instance_schema(Some(schema.clone()))].into(),
                &assumptions,
            )
        });
        work
    });
    eprintln!("call frame preparation: {samples:?}");
    crate::instrumentation::assert_constant_work(&samples);
}

/// One fixed call effect must not open every unrelated
/// retained composite. Setup, havoc and subsequent observation are outside the meter.
/// Exercise both a nested body and a body whose bound reads memory; neither
/// qualifies for the argument-direct shortcut.
#[test]
fn call_frame_preparation_must_not_open_unrelated_composites() {
    let mut curves = Vec::new();
    for memory_bound in [false, true] {
        let samples = [4_u64, 16, 64].map(|size| {
            let _session = VerificationSession::enter();
            let object = |index| Address::symbolic(Variable(8_700_000 + index));
            let body = if memory_bound {
                vec![
                    ResourceSpec::owned_memory(MemorySegment::new(
                        crate::kernel::program_expression::variable("length"),
                        crate::kernel::program_expression::int32_literal(0),
                        crate::kernel::program_expression::int32_literal(1),
                    )),
                    ResourceSpec::owned_memory(MemorySegment::new(
                        crate::kernel::program_expression::variable("p"),
                        crate::kernel::program_expression::int32_literal(0),
                        crate::kernel::program_expression::load(
                            crate::kernel::program_expression::variable("length"),
                        ),
                    )),
                ]
            } else {
                vec![ResourceSpec::composite(
                    ResourceAccessMode::Own,
                    "boxed".into(),
                    vec![crate::kernel::program_expression::variable("p")],
                    vec![ProgramType::Int32.ptr()],
                )]
            };
            let wrapper = CompositeResourceDefinition::new(
                "wrapper",
                vec![
                    program_parameter("p", ProgramType::Int32.ptr()),
                    program_parameter("length", ProgramType::Int32.ptr()),
                ],
                None,
                false,
                body,
                vec![],
            );
            assert!(!wrapper.has_argument_direct_body());
            let definitions = [boxed_definition(), wrapper];
            let mut residual = ResourceContext::new();
            let mut memory = SymbolicMemory::new();
            for index in 0..size {
                residual = residual.unchecked_with_fact(ResourceFact::own_composite(
                    "wrapper".into(),
                    vec![
                        crate::kernel::test_terms::int32_pointer(object(index)),
                        crate::kernel::test_terms::int32_pointer(object(1_000 + index)),
                    ],
                ));
                memory = memory.store(object(1_000 + index), int32(1));
            }
            let assumptions = PureFactContext::new();
            // The callee's effect and the observed retained cell are fixed at
            // all sizes. Every added wrapper is unrelated to either one.
            let written = crate::kernel::test_terms::int32_literal_range(object(2_000), 0, 1);
            let (kept, work) = crate::instrumentation::measure_deterministic_work(|| {
                call_kept_ownership(&residual, &definitions.into(), &assumptions)
            });
            let opened = kept.opened_resources_for_test().facts().len();
            let after = memory.with_call_memory_havoc(
                Variable(8_710_000),
                std::slice::from_ref(&written),
                &assumptions,
                Some(&kept),
            );
            assert_eq!(
                opened, 0,
                "opaque composites contribute no discovered ranges"
            );
            assert!(!CallKeptRanges::recorded_on(&after).is_some_and(|frame| {
                frame.holds_access(&object(0), 4, &assumptions)
                    || frame.holds_access(&object(1_000), 4, &assumptions)
            }));
            work
        });
        eprintln!("memory_bound={memory_bound}, sizes=[4,16,64], call framing work={samples:?}");
        curves.push(samples);
    }
    for samples in curves {
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 32),
            "fixed call framing opens unrelated composites: {samples:?}"
        );
    }
}

/// A call that hands back what many pointers name reads each again after the
/// call. Recognizing a pointer whose cell the caller held is one indexed
/// lookup: linear in the ranges, and flat in what else the caller holds.
#[test]
fn settling_loaded_ranges_is_one_lookup_per_range() {
    let work = |ranges: u64, unrelated: u64| {
        let _session = VerificationSession::enter();
        let record = |index: u64| Address::symbolic(Variable(792_000 + index));
        let residual = (0..ranges + unrelated).fold(ResourceContext::new(), |residual, index| {
            residual.unchecked_with_fact(ResourceFact::own_memory(
                crate::kernel::test_terms::int32_literal_range(record(index), 0, 2),
            ))
        });
        let assumptions = PureFactContext::new();
        let before = ExecutionState::new().begin_function_entry_memory();
        let mut after = before.clone();
        after.set_memory(before.memory().clone().with_call_memory_havoc(
            Variable(792_900),
            &[crate::kernel::test_terms::int32_literal_range(
                record(ranges),
                0,
                1,
            )],
            &assumptions,
            None,
        ));
        let read = |state: &ExecutionState| {
            (0..ranges)
                .map(|index| {
                    let point = state.program_point().for_exact_read();
                    let place = crate::kernel::Load::at(point, &record(index)).address();
                    let range = crate::kernel::test_terms::int32_literal_range(place, 0, 1);
                    (true, vec![range])
                })
                .collect::<Vec<_>>()
        };
        let (earlier, mut later) = (read(&before), read(&after));
        assert_ne!(earlier, later);
        let kept = call_kept_ownership(&residual, &[].into(), &assumptions);
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            settle_loaded_ranges(&mut later, &earlier, &|cell| {
                kept.member_holding(cell, 8, &assumptions).is_some()
            });
        });
        for ((_, earlier), (_, later)) in earlier.iter().zip(&later) {
            assert_eq!(earlier[0].base(), later[0].base());
        }
        work
    };
    let ranges = [4u64, 8, 16, 32, 64].map(|ranges| work(ranges, 0));
    let unrelated = [0u64, 16, 64, 256].map(|unrelated| work(4, unrelated));
    assert!(ranges[0] > 0, "the lookups are measured");
    assert!(
        ranges.windows(2).all(|pair| pair[1] <= pair[0] * 2 + 16),
        "settling grows faster than its ranges: {ranges:?}"
    );
    assert!(
        unrelated.iter().all(|work| *work <= unrelated[0] + 16),
        "settling visits unrelated owners: {unrelated:?}"
    );
}
