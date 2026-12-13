// Scaling tests of `src/kernel/equality_graph/int32_load_tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

// The old-word forms of the parent module's helpers, which these scaling
// tests still use.
fn var(id: u64) -> OldMachineTerm {
    OldMachineTerm::var(Variable(id))
}
fn address(id: u64) -> Address {
    Address::new("array".into(), AddressOffset::scale_int32(var(id), 4))
}
fn load(point: &crate::kernel::ProgramPoint, pointer: &Address, bytes: u32) -> OldMachineTerm {
    OldMachineTerm::var(crate::kernel::eval::load_variable_for_exact_cell(
        point,
        pointer,
        crate::kernel::LoadKind::Int32,
        bytes,
    ))
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.5s in the parallel gate"]
fn int32_load_late_merge_and_fork_work_scales_with_affected_applications() {
    for size in [16u64, 64, 256, 1024] {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = memory();
        let point = crate::kernel::ProgramPoint::starting_at(memory.memory());
        let indexed = |index, suffix| {
            Address::new(
                "array".into(),
                AddressOffset::raw_add(
                    address(index).offset.clone(),
                    AddressOffset::variable(Variable(100 + suffix)),
                ),
            )
        };
        let mut graph = EqualityGraph::default();
        for i in 0..size {
            graph.add_int32_equality(&load(&point, &indexed(1, i), 4), &var(10_000 + i));
            graph.add_int32_equality(&load(&point, &indexed(2, i), 4), &var(20_000 + i));
        }
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                graph.add_int32_equality(&var(1), &var(2));
                for i in 0..size {
                    assert!(graph.are_int32_equal(&var(10_000 + i), &var(20_000 + i)));
                }
            })
        });
        assert!(work < 200 * size as usize, "size={size}, work={work}");
        assert!(
            map_work < 1500 * size as usize * (size.ilog2() as usize + 1),
            "size={size}, map work={map_work}"
        );
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                for i in 0..size {
                    let mut branch = graph.clone();
                    branch.add_int32_equality(&var(30_000 + i), &var(1));
                    let fresh = load(&point, &indexed(30_000 + i, 0), 4);
                    assert!(branch.are_int32_equal(&fresh, &var(10_000)));
                }
            })
        });
        assert!(work < 250 * size as usize, "size={size}, fork work={work}");
        assert!(
            map_work < 1500 * size as usize * (size.ilog2() as usize + 1),
            "size={size}, fork map work={map_work}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn int32_load_nested_registration_and_late_closure_are_iterative_and_scale() {
    for size in [16u64, 64, 256, 1024] {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = memory();
        let point = crate::kernel::ProgramPoint::starting_at(memory.memory());
        let nested = |mut value| {
            for _ in 0..size {
                value = load(
                    &point,
                    &Address::new("array".into(), AddressOffset::scale_int32(value, 4)),
                    4,
                );
            }
            value
        };
        let left = nested(var(1));
        let right = nested(var(2));
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let mut graph = EqualityGraph::default();
                assert!(!graph.are_int32_equal(&left, &right));
                graph.add_int32_equality(&var(1), &var(2));
                assert!(graph.are_int32_equal(&left, &right));
            })
        });
        assert!(work < 300 * size as usize, "size={size}, work={work}");
        assert!(
            map_work < 2000 * size as usize * (size.ilog2() as usize + 1),
            "size={size}, map work={map_work}"
        );
    }
}

#[test]
fn raw_read_address_registration_does_not_walk_memory_history() {
    let mut baseline = None;
    for size in [0u64, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let owner = address(87);
        let field = owner.offset_by_bytes(8);
        let before = SymbolicMemory::new();
        let execution = before.with_block("local:raw-read", 8).store(
            SymbolicMemory::local_pointer("raw-read"),
            ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(0u32.into())),
        );
        let load = |memory: &SymbolicMemory| {
            OldMachineTerm::read_named(
                ProgramPoint::at(&(intern_memory_ref(memory))),
                Box::new(field.clone()),
                crate::kernel::LoadKind::Int32,
            )
        };
        let backing = owner.with_offset(AddressOffset::scale_int32(load(&execution), 4));
        let after = execution.clone().store(
            backing.offset_by_int32_elements(crate::kernel::MachineOperandView::Old(&var(88))),
            ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(7u32.into())),
        );
        let selected = owner.with_offset(AddressOffset::scale_int32(load(&after), 4));
        let mut graph = EqualityGraph::default();
        for extra in 0..size {
            graph.add_int32_equality(&var(10_000 + 2 * extra), &var(10_001 + 2 * extra));
        }
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            let class = graph
                .address_class(&selected)
                .expect("register the selected read address");
            assert_eq!(graph.address_class(&selected), Some(class));
        });
        let first = *baseline.get_or_insert(work);
        assert!(
            work <= first + 64 && work <= 1024,
            "size={size}, work={work}, baseline={first}"
        );
    }
}

/// R-mem at 16 and 128 bits: registering a signed read costs registering
/// a read plus what the written sign cast of its cell's unsigned read
/// costs, and one union, the same at every size, as the graph's unrelated classes and the class of the read's
/// address grow. A relation that looked for its partner read among the
/// graph's reads, or walked the address class, would grow with them.
#[test]
fn registering_a_signed_16_or_128_bit_read_costs_what_its_unsigned_read_costs() {
    use crate::kernel::{CarrierWidth as W, LoadKind as K, MachineIntegerType as M};
    for (signed_kind, unsigned_kind, from, to, width, bytes) in [
        (K::Int16, K::UInt16, M::UInt16, M::Int16, W::Bits16, 2),
        (K::Int128, K::UInt128, M::UInt128, M::Int128, W::Bits128, 16),
    ] {
        let mut samples = Vec::new();
        for size in [4_u64, 64, 512] {
            let _session = crate::kernel::VerificationSession::enter();
            let memory = memory();
            let read = |kind| {
                OldMachineTerm::var(crate::kernel::eval::load_variable_for_exact_cell(
                    &crate::kernel::ProgramPoint::starting_at(memory.memory()),
                    &address(1),
                    kind,
                    bytes,
                ))
            };
            let (signed, unsigned) = (read(signed_kind), read(unsigned_kind));
            let graph = EqualityGraph::default();
            {
                let mut state = graph.state.lock().expect("equality graph");
                for index in 0..size {
                    // Unrelated classes, and a growing class of the address.
                    state.terms.add_typed_equality(
                        width,
                        &var(600_000 + index),
                        &var(700_000 + index),
                    );
                    state
                        .terms
                        .add_int32_equality(&var(1), &var(800_000 + index));
                }
            }
            let measure = |term: &OldMachineTerm| {
                let branch = graph.clone();
                let mut state = branch.state.lock().expect("equality graph");
                crate::instrumentation::measure_deterministic_work(|| {
                    state.terms.register_typed(width, term)
                })
                .1
            };
            let written = OldMachineTerm::machine_integer_cast(from, to, unsigned.clone());
            // Warm the session's read observations, so each sample below is
            // the graph's own work.
            for term in [&unsigned, &signed, &written] {
                measure(term);
            }
            let unsigned_units = measure(&unsigned);
            let signed_units = measure(&signed);
            let written_units = measure(&written);
            // The signed read's own registration costs what the unsigned
            // read's does; its relation costs what the written cast of the
            // unsigned read costs, plus its queue entry and one union.
            assert!(
                signed_units <= unsigned_units + written_units + 8,
                "{signed_kind:?}: size={size}, signed {signed_units}, \
                 unsigned {unsigned_units}, written cast {written_units}"
            );
            samples.push((unsigned_units, signed_units, written_units));
        }
        assert!(
            samples.iter().all(|sample| *sample == samples[0]),
            "{signed_kind:?}: (unsigned, signed, written cast) work grew: {samples:?}"
        );
    }
}

#[test]
fn nested_named_pointer_reads_ignore_unrelated_definitions() {
    let costs = [16u64, 64, 256, 1024].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let point = crate::kernel::ProgramPoint::starting_at(memory().memory());
        let load = |address: &Address, bytes| {
            OldMachineTerm::var(crate::kernel::eval::load_variable_for_exact_cell(
                &point,
                address,
                crate::kernel::LoadKind::Int32,
                bytes,
            ))
        };
        for index in 0..size {
            point.symbolic_pointer_load(&address(950_000 + index), ProgramType::Int32Pointer);
        }
        let field = address(940_061);
        let arena = Address::symbolic(Variable(940_062));
        let mut graph = EqualityGraph::default();
        graph.add_equality(&Address::loaded_value_at(&point, &field), &arena);
        let named_read = |address: &Address| {
            let value = Address::loaded(&load(address, 8)).unwrap();
            graph.register_pointer_read_definition_at(&value, &point, address);
            value
        };
        let named_arena = named_read(&field);
        let direct = named_read(&arena.offset_by_bytes(8));
        let indirect = named_read(&named_arena.offset_by_bytes(8));
        let (equal, work) = crate::instrumentation::measure_deterministic_work(|| {
            let direct =
                direct.offset_by_elements(crate::kernel::MachineOperandView::Old(&var(940_063)), 4);
            let indirect = indirect
                .offset_by_elements(crate::kernel::MachineOperandView::Old(&var(940_063)), 4);
            graph.are_int32_equal(&load(&direct, 4), &load(&indirect, 4))
        });
        assert!(equal);
        work
    });
    assert!(
        costs[0] > 0 && costs.iter().all(|work| *work <= costs[0] + 128),
        "{costs:?}"
    );
}
