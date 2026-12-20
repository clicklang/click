// Scaling tests of `src/kernel/tests/wide_address_tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn wide_address_symbolic_arrays_keep_typed_loads_and_bounded_work() {
    for ty in [ProgramType::Int128, ProgramType::UInt128] {
        let mut samples = Vec::new();
        for count in [16, 64, 256, 1024, 1_000_000] {
            let _session = crate::kernel::VerificationSession::enter();
            let base = SymbolicMemory::global_pointer("wide-run");
            let at = |index| base.offset_by_bytes(index * 16);
            let zero = value(
                &ExecutionState::new(),
                if ty == ProgramType::Int128 {
                    crate::kernel::program_expression::int128_literal(0)
                } else {
                    crate::kernel::program_expression::uint128_literal(0)
                },
            );
            let function = program_function(
                ProgramType::Int32,
                "wide_array",
                vec![],
                program_return(crate::kernel::program_expression::int32_literal(0)),
            )
            .with_global_arrays(vec![GlobalArray::new_with_kernel_name(
                "wide-run",
                "wide-run",
                ty,
                count,
                ArrayContents::new(count, zero, []),
            )]);
            let (entry, setup_work) = crate::instrumentation::measure_deterministic_work(|| {
                initialize_program_function_globals(&ExecutionState::new(), &function)
            });
            let memory = entry.memory().clone();
            // Entry declares the array without contents; a read of an
            // element is its typed entry load.
            assert_eq!(memory.cells.representation_len(), 0);
            let state = ExecutionState::new()
                .with_memory(memory.clone())
                .with_resource_context(ResourceContext::new().unchecked_with_facts([
                    ResourceFact::view_memory(crate::kernel::test_terms::int32_width_range(
                        at(count - 1),
                        0,
                        1,
                        16,
                    )),
                ]));
            let (loaded, read_work) = crate::instrumentation::measure_deterministic_work(|| {
                value(
                    &state,
                    crate::kernel::program_expression::typed_load(
                        crate::kernel::program_expression::typed_pointer_value(
                            at(count - 1),
                            ty.ptr(),
                        ),
                        ty,
                    ),
                )
            });
            assert_eq!(loaded.program_type(), ty);
            let machine = MachineIntegerType::from_program_type(ty).unwrap();
            let (format, word) = loaded.written_integer_operand().expect("loaded integer");
            assert_eq!(format, machine);
            assert!(machine.accepts_wide_operand(word));
            let replacement = value(
                &ExecutionState::new(),
                if ty == ProgramType::Int128 {
                    crate::kernel::program_expression::int128_literal(i128::MIN)
                } else {
                    crate::kernel::program_expression::uint128_literal(u128::MAX)
                },
            );
            let changed = memory
                .without_possible_aliasing_cells(&at(count - 1), 16, &PureFactContext::new())
                .store(at(count - 1), replacement.clone());
            assert_eq!(changed.known_value(&at(count - 1)), Some(replacement));
            assert!(changed.known_value(&at(count - 2)).is_none());
            samples.push(setup_work + read_work);
        }
        assert!(samples.iter().all(|work| *work < 4096), "{samples:?}");
        assert!(
            samples.iter().max().unwrap() - samples.iter().min().unwrap() <= 128,
            "{samples:?}"
        );
    }
}

#[test]
fn complete_byte_array_address_check_costs_no_work_per_unread_byte() {
    let mut costs = Vec::new();
    for width in [16, 256, 4096, 65536] {
        let state = normal(
            ExecutionState::new(),
            program_declare("bytes", ProgramType::UInt8.array(width)),
        );
        let checked = crate::kernel::program_expression::checked_object_address(
            crate::kernel::program_expression::typed_load(
                crate::kernel::program_expression::variable("bytes"),
                ProgramType::UInt8.array(width),
            ),
        );
        let (address, work) =
            crate::instrumentation::measure_deterministic_work(|| value(&state, checked));
        assert!(matches!(address, ProgramValue::Pointer(_)));
        costs.push(work);
    }
    assert!(
        costs.windows(2).all(|pair| pair[1] <= pair[0]),
        "address formation walked unread byte contents: {costs:?}"
    );
}

#[test]
fn checked_record_addresses_keep_their_nominal_pointee_at_constant_cost() {
    use crate::kernel::program_expression::{checked_record_address, variable};

    let record = ProgramType::struct_type("packet");
    let mut costs = Vec::new();
    for width in [1, 16, 256, 4096, 65536] {
        let state = normal(
            ExecutionState::new(),
            program_declare("bytes", ProgramType::UInt8.array(width)),
        );
        let checked = checked_record_address(variable("bytes"), record, width);
        let (address, work) =
            crate::instrumentation::measure_deterministic_work(|| value(&state, checked));
        assert_eq!(address.program_type(), record.ptr());
        costs.push(work);
    }
    assert!(
        costs.windows(2).all(|pair| pair[1] <= pair[0]),
        "address formation walked unread record contents: {costs:?}"
    );
}
