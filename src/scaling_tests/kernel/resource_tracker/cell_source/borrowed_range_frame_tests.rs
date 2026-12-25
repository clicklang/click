// Scaling tests of `src/kernel/resource_tracker/cell_source.rs` (module `borrowed_range_frame_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn borrowed_range_frame_is_indexed_full_width_and_authority_scoped() {
    use crate::kernel::test_terms as t;
    for size in [16u64, 64, 256, 1024] {
        let _session = crate::kernel::VerificationSession::enter();
        let field = Address::symbolic(Variable(9_897_001));
        let data = Address::symbolic(Variable(9_897_002));
        let count = t::int32_variable(9_897_003);
        let backing = t::int32_width_range(data, 0, &count, 4);
        let descriptor = t::int32_literal_range(field.clone(), 0, 2);
        let mut partition = ResourceContext::new()
            .unchecked_with_fact(ResourceFact::own_memory(backing.clone()))
            .unchecked_with_fact(ResourceFact::view_memory(descriptor.clone()));
        for index in 0..size {
            partition = partition.unchecked_with_fact(ResourceFact::own_memory(
                t::int32_literal_range(Address::symbolic(Variable(9_898_000 + index)), 0, 4),
            ));
        }
        let bare = partition.clone();
        let view = ResourceFact::view_memory(descriptor.clone());
        let support = partition.occurrences_for_fact(&view)[0];
        let ledger = BorrowLedger::new();
        let holder = ledger.fresh_participant().unwrap();
        let opening = ledger
            .borrowed_contract_input(holder, support, view.clone(), None)
            .unwrap();
        let ledger = ledger.apply(&opening.transition).unwrap();
        assert!(ledger.permits_view(
            holder,
            &opening.description,
            opening.root_share,
            &PureFactContext::new()
        ));
        let partition = partition.with_borrow_dependency(
            support,
            BorrowBinding {
                borrow: opening.borrow,
                scope: opening.scope,
                share: opening.root_share,
                support,
                viewed: view,
                hold: None,
            },
        );
        // The automatic store path must use the same borrow authority.
        // Choose a fixed-size owner beside the borrowed two-word descriptor.
        let write = Address::symbolic(Variable(9_898_000));
        let keeps = |resources: &ResourceContext, read: &Address, bytes: u32| {
            let facts = PureFactContext::new().with_store_owner(Some(resources.clone()));
            let footprint = facts.owned_store_footprint(&write, 4);
            facts.access_owned_apart_from_store(&footprint, &write, read, bytes)
        };
        assert!(!keeps(&bare, &field, 8));
        assert!(!keeps(&partition, &field, 12));
        assert!(!keeps(&partition, &write, 4));
        let facts = PureFactContext::new().with_store_owner(Some(partition.clone()));
        let (kept, work) = crate::instrumentation::measure_deterministic_work(|| {
            let footprint = facts.owned_store_footprint(&write, 4);
            facts.access_owned_apart_from_store(&footprint, &write, &field, 8)
        });
        assert!(kept);
        assert!(work < 200, "borrowed store read: size={size}, work={work}");
        // Sibling fields under the descriptor's base do not hide its view,
        // and one without a borrow keeps nothing.
        let mut siblings = partition.clone();
        for index in 0..size as u32 {
            let range = t::int32_literal_range(field.clone(), 4 + index, 5 + index);
            siblings = siblings.unchecked_with_fact(if index % 2 == 0 {
                ResourceFact::view_memory(range)
            } else {
                ResourceFact::own_memory(range)
            });
        }
        assert!(!keeps(&siblings, &field, 12));
        assert!(!keeps(&siblings, &field.offset_by_bytes(16), 4));
        assert!(keeps(&siblings, &field.offset_by_bytes(20), 4));
        let facts = PureFactContext::new().with_store_owner(Some(siblings));
        let (kept, work) = crate::instrumentation::measure_deterministic_work(|| {
            let footprint = facts.owned_store_footprint(&write, 4);
            facts.access_owned_apart_from_store(&footprint, &write, &field, 8)
        });
        assert!(kept);
        assert!(work < 200, "view beside siblings: size={size}, work={work}");

        let authority = Proposition::ResourceComposition(partition);
        let context = PureFactContext::new()
            .assume_proposition(authority.clone())
            .assume_condition_field(
                t::root_condition::signed_less_equal(t::int32_literal(0), count.clone()),
                true,
            )
            .assume_condition_field(
                t::root_condition::signed_less_equal(count.clone(), t::int32_literal(536870911)),
                true,
            );
        let bare =
            PureFactContext::new().assume_proposition(Proposition::ResourceComposition(bare));
        assert!(typed_range_disjoint_from_pointer_evidence(&backing, &field, 8, &bare).is_none());
        let (proof, work) = crate::instrumentation::measure_deterministic_work(|| {
            typed_range_disjoint_from_pointer_evidence(&backing, &field, 8, &context)
        });
        assert!(
            proof.is_some(),
            "held view is separate from the backing owner"
        );
        eprintln!("borrowed range frame: owners={size}, work={work}");
        assert!(work < 200, "size={size}, work={work}");
        let wider_range = t::int32_width_range(
            backing.base().clone(),
            0,
            t::int32_sum(count.clone(), t::int32_literal(1)),
            4,
        );
        assert!(
            typed_range_disjoint_from_pointer_evidence(&wider_range, &field, 8, &context).is_none()
        );
        let overlapping = context.clone().assume_condition_field(
            StoredConditionTerm::address_equal(&backing.base().clone(), &field.clone()),
            true,
        );
        assert!(
            typed_range_disjoint_from_pointer_evidence(&backing, &field, 8, &overlapping).is_none()
        );
        assert!(
            typed_range_disjoint_from_pointer_evidence(&backing, &field, 12, &context).is_none()
        );
        assert!(
            typed_range_disjoint_from_pointer_evidence(&descriptor, &field, 8, &context).is_none()
        );
        let views = ResourceContext::new()
            .unchecked_with_fact(ResourceFact::view_memory(backing.clone()))
            .unchecked_with_fact(ResourceFact::view_memory(descriptor));
        let views =
            PureFactContext::new().assume_proposition(Proposition::ResourceComposition(views));
        assert!(typed_range_disjoint_from_pointer_evidence(&backing, &field, 8, &views).is_none());
    }
}
