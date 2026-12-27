use super::*;

#[test]
fn subrange_law_does_not_enumerate_the_interval() {
    for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
        let constant = |n: u64| KernelTerm::machine_word(format, n.into());
        let costs = [4u64, 64, 4096, 1_000_000].map(|length| {
            let _session = crate::kernel::VerificationSession::enter();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                crate::kernel::prove_separation_subrange(
                    Pointer::new(
                        Address::symbolic(Variable(8_390_000)),
                        ProgramType::Int64.ptr(),
                    ),
                    8,
                    format,
                    &constant(0),
                    &constant(length),
                    &constant(1),
                    &constant(length - 1),
                )
            });
            work
        });
        assert!(costs[0] > 0);
        assert!(
            costs.iter().all(|cost| *cost == costs[0]),
            "{format:?}: {costs:?}"
        );
    }
}

/// The span premise folds a literal distance, and `Integer` arithmetic charges
/// a numeral's bits. So the cost may follow the length of the written numeral,
/// and nothing else about the distance. The laws take no state or facts.
#[test]
fn elements_laws_cost_the_length_of_the_index_numeral_not_the_distance() {
    for format in [
        MachineIntegerType::Int32,
        MachineIntegerType::Int64,
        MachineIntegerType::UInt64,
    ] {
        let term = |n: u32| match format {
            MachineIntegerType::Int32 => KernelTerm::int32_literal(n),
            _ => KernelTerm::machine_word(format, n.into()),
        };
        for width in [1, 8, 16] {
            let cost = |distance: u32| {
                let _session = crate::kernel::VerificationSession::enter();
                let base = Pointer::new(
                    Address::symbolic(Variable(8_390_001)),
                    ProgramType::Int64.ptr(),
                );
                // The address law builds the same two addresses.
                [
                    crate::kernel::prove_separation_elements,
                    crate::kernel::prove_separation_distinct_elements,
                ]
                .map(|law| {
                    crate::instrumentation::measure_deterministic_work(|| {
                        law(
                            base.clone(),
                            width,
                            format,
                            MachineOperandView::Shared(&term(0)),
                            MachineOperandView::Shared(&term(distance)),
                        )
                    })
                    .1
                })
            };
            let mut previous = cost(1 << 3);
            assert!(previous.iter().all(|work| *work > 0));
            for bits in 4..31 {
                // The shortest and longest distances of one numeral length.
                let shortest = cost((1 << bits) + 1);
                let longest = cost((1 << (bits + 1)) - 2);
                assert_eq!(shortest, longest, "{format:?} * {width}, {bits} bits");
                for (work, before) in shortest.iter().zip(previous) {
                    assert!(
                        *work <= before + 32,
                        "{format:?} * {width}, {bits} bits: {before} then {work}"
                    );
                }
                previous = shortest;
            }
        }
    }
}

#[test]
fn conjunction_construction_and_index_keys_do_not_rewalk_prefixes() {
    use std::hash::{Hash, Hasher};
    let costs = [16usize, 32, 64, 128].map(|n| {
        let _session = crate::kernel::VerificationSession::enter();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut expression = Resource::Emp;
            for i in 0..n {
                expression = Resource::star(expression, Resource::Parameter(Variable(i as u64)));
                // Fact indexes hash the new descriptor at each written step.
                let mut key = std::collections::hash_map::DefaultHasher::new();
                expression.hash(&mut key);
                std::hint::black_box(key.finish());
                // A named law must reuse the selected operand, not expand it.
                crate::kernel::prove_resource_law(
                    "click::separation::contains_refl",
                    &[expression.clone()],
                )
                .unwrap();
            }
        });
        work
    });
    assert!(costs[0] > 0);
    for pair in costs.windows(2) {
        assert!(pair[1] <= 3 * pair[0], "{costs:?}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.8s in the parallel gate"]
fn conjunction_lowering_visits_written_operands_not_ambient_facts() {
    fn cost(n: usize, right_nested: bool, ambient: usize, memory: bool) -> usize {
        let _session = crate::kernel::VerificationSession::enter();
        let mut resource = SpecResource::Value(Resource::Emp);
        for i in 0..n {
            let leaf = SpecResource::Value(if memory {
                Resource::Memory(crate::kernel::test_terms::int32_range(
                    Address::symbolic(Variable(8_391_000)),
                    KernelTerm::int32_literal(0),
                    crate::kernel::test_terms::int32_variable(8_392_000 + i as u64),
                ))
            } else {
                Resource::Parameter(Variable(i as u64))
            });
            resource = if right_nested {
                SpecResource::Star(Box::new(leaf), Box::new(resource))
            } else {
                SpecResource::Star(Box::new(resource), Box::new(leaf))
            };
        }
        let mut assumptions = PureFactContext::new();
        for i in 0..ambient {
            assumptions = assumptions.assume_proposition(Proposition::ResourceContains {
                parent: Box::new(Resource::Parameter(Variable(i as u64))),
                child: Box::new(Resource::Parameter(Variable(i as u64 + 1))),
            });
        }
        let proposition = SpecProposition::ResourceSeparate {
            left: resource,
            right: SpecResource::Value(Resource::Emp),
        };
        let (paths, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::spec::lower_spec_proposition_at_state_with_loop_entry(
                &ExecutionState::new(),
                &proposition,
                None,
                &assumptions,
                &mut ExecutionBudget::default(),
            )
            .unwrap()
        });
        assert_eq!(paths.len(), 1);
        work
    }
    for (right_nested, memory) in [(false, false), (true, false), (false, true), (true, true)] {
        let costs = [16, 32, 64, 128].map(|n| cost(n, right_nested, 0, memory));
        assert!(costs[0] > 0);
        for pair in costs.windows(2) {
            assert!(pair[1] <= 3 * pair[0], "{costs:?}");
        }
        assert_eq!(
            cost(64, right_nested, 0, memory),
            cost(64, right_nested, 4096, memory)
        );
    }
}

#[test]
fn viewable_restrict_does_not_walk_compositions_or_enumerate_memory() {
    let costs = [4u32, 16, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let mut parent = Resource::Emp;
        for i in 0..size {
            parent = Resource::star(parent, Resource::Parameter(Variable(i as u64)));
        }
        let memory = SymbolicMemory::new();
        let range = Resource::Memory(crate::kernel::test_terms::int32_literal_range(
            Address::symbolic(Variable(8_390_100)),
            0,
            size,
        ));
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            prove_viewable_restrict(
                &memory,
                Default::default(),
                parent,
                Resource::Parameter(Variable(0)),
            );
            prove_viewable_restrict(&memory, Default::default(), range.clone(), range);
        });
        work
    });
    assert!(costs[0] > 0);
    assert!(costs.iter().all(|cost| *cost == costs[0]), "{costs:?}");
}

#[test]
fn element_containment_does_not_enumerate_its_interval() {
    for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
        let constant = |n: u64| KernelTerm::machine_word(format, n.into());
        let costs = [4u64, 64, 4096, 1_000_000].map(|length| {
            let _session = crate::kernel::VerificationSession::enter();
            crate::instrumentation::measure_deterministic_work(|| {
                crate::kernel::prove_separation_contains_element(
                    Pointer::new(
                        Address::symbolic(Variable(8_390_002)),
                        ProgramType::Int64.ptr(),
                    ),
                    8,
                    format,
                    &constant(0),
                    &constant(length),
                    &constant(length - 1),
                )
            })
            .1
        });
        assert!(costs[0] > 0);
        assert!(
            costs.iter().all(|cost| *cost == costs[0]),
            "{format:?}: {costs:?}"
        );
    }
}

#[test]
fn rebase_law_does_not_enumerate_its_interval() {
    for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
        let constant = |n: u64| KernelTerm::machine_word(format, n.into());
        let costs = [4u64, 64, 4096, 1_000_000].map(|length| {
            let _session = crate::kernel::VerificationSession::enter();
            crate::instrumentation::measure_deterministic_work(|| {
                crate::kernel::prove_separation_rebase(
                    Pointer::new(
                        Address::symbolic(Variable(8_390_003)),
                        ProgramType::Int64.ptr(),
                    ),
                    8,
                    format,
                    &constant(1),
                    &constant(length),
                )
            })
            .1
        });
        assert!(costs[0] > 0);
        assert!(
            costs.iter().all(|cost| *cost == costs[0]),
            "{format:?}: {costs:?}"
        );
    }
}
