// Scaling tests of `src/kernel/loops.rs` (module `v10_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.3s in the parallel gate"]
fn loop_view_partition_uses_alias_graph_without_scanning_ambient_ranges() {
    let _session = crate::kernel::VerificationSession::enter();
    let source = Address::symbolic(Variable(916_100));
    let alias = Address::symbolic(Variable(916_101));
    let source_value = Pointer::new(source.clone(), ProgramType::UInt8.ptr());
    // Respelling a copied pointer retains its origin; address equality alone
    // cannot turn an independently originated pointer into this owner.
    let cursor = source_value.clone().with_address(alias.clone());
    let owner = ResourceFact::own_memory(MemoryRange::from_pointer_value(
        &source_value,
        &crate::kernel::test_terms::int32_literal(0),
        &crate::kernel::test_terms::int32_literal(8),
        1,
    ));
    let target = source.with_offset(AddressOffset::constant(2));
    let assumptions = PureFactContext::new().assume_condition_field(
        StoredConditionTerm::address_equal(&alias.clone(), &target),
        true,
    );
    let spec = ResourceSpec::new(
        ResourceTerm::Memory(
            MemorySegment::new(
                crate::kernel::program_expression::variable("cursor"),
                crate::kernel::program_expression::int32_literal(0),
                crate::kernel::program_expression::int32_literal(4),
            )
            .with_element_width(1),
        ),
        ResourceAccessMode::View,
        ResourceQuantity::One,
        ResourceTransferRole::Borrow,
        ResourceStateSource::Entry,
    )
    .unwrap();
    let mut costs = Vec::new();
    for size in [16, 64, 256, 1024] {
        let mut resources =
            ResourceContext::new_with_equalities(&assumptions).unchecked_with_fact(owner.clone());
        for index in 0..size {
            resources = resources.unchecked_with_fact(ResourceFact::view_memory(
                crate::kernel::test_terms::int32_width_range(
                    source.clone(),
                    (index + 1) * 16,
                    (index + 1) * 16 + 8,
                    1,
                ),
            ));
        }
        resources.synchronize_memory_equalities(&assumptions);
        let state = ExecutionState::new()
            .with_local("cursor", ProgramValue::Pointer(cursor.clone()))
            .with_resource_context(resources);
        let (partition, work) = crate::instrumentation::measure_deterministic_work(|| {
            loop_declared_and_withheld_resources(
                &state,
                std::slice::from_ref(&spec),
                &assumptions,
                &mut ExecutionBudget::default(),
                false,
            )
            .unwrap()
            .unwrap()
        });
        assert!(partition.1.contains_exact_representation(&owner));
        assert!(partition.0.satisfies_fact(
            &ResourceFact::view_memory(MemoryRange::from_pointer_value(
                &cursor,
                &crate::kernel::test_terms::int32_literal(0),
                &crate::kernel::test_terms::int32_literal(4),
                1
            ),),
            &assumptions
        ));
        assert!(
            loop_declared_and_withheld_resources(
                &state,
                std::slice::from_ref(&spec),
                &PureFactContext::new(),
                &mut ExecutionBudget::default(),
                false,
            )
            .unwrap()
            .is_err()
        );
        let independently_originated = state.with_local(
            "cursor",
            ProgramValue::typed_pointer(alias.clone(), ProgramType::UInt8.ptr()),
        );
        assert!(
            loop_declared_and_withheld_resources(
                &independently_originated,
                std::slice::from_ref(&spec),
                &assumptions,
                &mut ExecutionBudget::default(),
                false,
            )
            .unwrap()
            .is_err()
        );
        costs.push(work);
    }
    assert!(costs.iter().all(|work| *work <= costs[0] * 2), "{costs:?}");
}

/// A loop whose calls may write unnamed memory separates its owners from the
/// borrowed memory in one pass over each, not one per pair.
#[test]
fn a_loop_head_separates_owners_from_views_without_pairing_them() {
    let mut costs = Vec::new();
    for size in [4u32, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut ledger = crate::kernel::BorrowLedger::new();
        let mut owned = ResourceContext::new();
        for index in 0..size {
            let escrow = ResourceFact::own_memory(memory_range(2 * index, 2 * index + 1));
            let support = ResourceContext::new()
                .unchecked_with_fact(escrow.clone())
                .unique_owned_occurrence_for_fact(&escrow)
                .unwrap()
                .0;
            let owner = ledger.fresh_participant().unwrap();
            let opening = ledger.lend(owner, owner, support, escrow).unwrap();
            ledger = ledger.apply(&opening.transition).unwrap();
            owned = owned
                .unchecked_with_fact(ResourceFact::view_memory(memory_range(
                    2 * index,
                    2 * index + 1,
                )))
                .unchecked_with_fact(ResourceFact::own(Resource::Token {
                    name: format!("held-{index}"),
                    arguments: vec![].into(),
                }));
        }
        let (requirements, work) = crate::instrumentation::measure_deterministic_work(|| {
            loop_head_borrow_requirements(
                &ledger,
                Some(&[MemoryRange::unnamed_footprint()]),
                &owned,
            )
            .unwrap()
        });
        assert!(requirements.is_empty());
        costs.push((size, work));
    }
    for pair in costs.windows(2) {
        assert!(pair[1].1 <= pair[0].1 * 5, "{costs:?}");
    }
}
