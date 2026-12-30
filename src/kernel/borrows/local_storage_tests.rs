use super::*;
use crate::kernel::{Address, AddressOffset, SymbolicMemory};

fn view(index: usize, end: u32) -> CheckedResourceFact {
    CheckedResourceFact {
        fact: ResourceFact::view_memory(crate::kernel::test_terms::int32_literal_range(
            Address::new(
                format!("local:borrow-{index}").into(),
                AddressOffset::constant(0),
            ),
            0,
            end,
        )),
        role: ResourceTransferRole::Borrow,
        state_source: ResourceStateSource::Entry,
        clause_position: None,
        section_index: None,
        selected_mutex_source: None,
        mutex_storage: None,
    }
}

fn plan() -> StableViewTransferPlan {
    let ledger = BorrowLedger::new();
    plan_stable_view_transfer(
        &ResourceContext::new(),
        &[],
        &PureFactContext::new(),
        &ledger,
        ledger.fresh_participant().unwrap(),
        ledger.fresh_participant().unwrap(),
    )
    .unwrap()
}

#[test]
fn local_views_preserve_aliases_check_bounds_and_mint_no_owned_escrow() {
    let memory = SymbolicMemory::new().with_block(
        view(0, 2).fact.memory_range().unwrap().base().base.clone(),
        8,
    );
    let assumptions = PureFactContext::new();
    let mut plan = plan();
    plan.lend_local_views(&memory, &[view(0, 2), view(0, 1), view(0, 2)], &assumptions)
        .unwrap();
    assert!(plan.ledger.invariant_holds());
    assert_eq!(plan.stable_views.len(), 2);
    assert!(plan.escrowed_owners.is_empty());
    assert!(plan.caller_resources_after_requirements.is_empty());
    let entry = plan.ledger.clone();
    assert_eq!(plan.recheck_entry(plan.caller_ledger()).unwrap(), entry);
    let recovery = plan
        .recover_stable_views(&assumptions, &BTreeMap::new(), &[])
        .unwrap();
    assert!(recovery.resources.is_empty());
    assert!(recovery.restorations.is_empty());
    assert!(recovery.terminal_ledger.invariant_holds());
    let mut outside = self::plan();
    assert!(
        outside
            .lend_local_views(&memory, &[view(0, 3)], &assumptions)
            .is_err()
    );
    let ended = memory.without_local_block(&view(0, 2).fact.memory_range().unwrap().base().base);
    assert!(
        outside
            .lend_local_views(&ended, &[view(0, 1)], &assumptions)
            .is_err()
    );
}

fn lend_memory(
    ledger: &BorrowLedger,
    lender: BorrowParticipantId,
    borrower: BorrowParticipantId,
    range: MemoryRange,
) -> BorrowOpening {
    let owner = ResourceFact::own_memory(range);
    let support = ResourceContext::new()
        .unchecked_with_fact(owner.clone())
        .unique_owned_occurrence_for_fact(&owner)
        .unwrap()
        .0;
    ledger.lend(lender, borrower, support, owner).unwrap()
}

#[test]
fn automatic_storage_retirement_uses_the_retained_backing_identity() {
    let slot = SymbolicMemory::local_lifetime_pointer(1, "buffer");
    let other = SymbolicMemory::local_lifetime_pointer(2, "buffer");
    let bound = crate::kernel::test_terms::int32_variable(91);
    let symbolic = crate::kernel::test_terms::int32_range(
        Address::symbolic(Variable(90)),
        crate::kernel::test_terms::int32_literal(0),
        bound.clone(),
    )
    .with_provenance(slot.clone());
    let ledger = BorrowLedger::new();
    let lender = ledger.fresh_participant().unwrap();
    let borrower = ledger.fresh_participant().unwrap();
    let empty = lend_memory(
        &ledger,
        lender,
        borrower,
        crate::kernel::test_terms::int32_range(symbolic.base().clone(), bound.clone(), bound)
            .with_provenance(slot.clone()),
    );
    let ledger = ledger.apply(&empty.transition).unwrap();
    assert!(
        ledger
            .automatic_storage_retirement_refusal(&slot.base, &AllocationSize::int32(16u32))
            .is_none()
    );

    let opening = lend_memory(&ledger, lender, borrower, symbolic.clone());
    let ledger = ledger.apply(&opening.transition).unwrap();
    let refusal = ledger
        .automatic_storage_retirement_refusal(&slot.base, &AllocationSize::int32(16u32))
        .expect("the symbolic spelling retains the automatic object's identity");
    assert_eq!(refusal.category(), BorrowRefusalCategory::ActiveDependency);
    assert_eq!(
        refusal.subject().conflicting_resource_fact(),
        Some(&ResourceFact::view_memory(symbolic)),
    );
    assert!(
        ledger
            .automatic_storage_retirement_refusal(&other.base, &AllocationSize::int32(16u32))
            .is_none()
    );
    let returned = ledger
        .transfer(opening.root_share, borrower, lender)
        .unwrap();
    let closing = ledger.apply(&returned).unwrap();
    let ended = closing
        .apply(&closing.end(opening.scope, lender).unwrap())
        .unwrap();
    assert!(
        ended
            .automatic_storage_retirement_refusal(&slot.base, &AllocationSize::int32(16u32))
            .is_none()
    );
    assert!(
        ledger
            .automatic_storage_retirement_refusal(&slot.base, &AllocationSize::int32(16u32))
            .is_some()
    );
    assert!(ledger.invariant_holds());
    assert!(ended.invariant_holds());
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/borrows/local_storage_tests.rs");
}

#[test]
fn local_borrow_admission_distinguishes_overlap_from_missing_separation() {
    let requirement = view(0, 1);
    let range = requirement.fact.memory_range().unwrap();
    let memory = SymbolicMemory::new().with_block(range.base().base.clone(), 4);
    let backing = LocalViewBacking::check(&memory, &requirement.fact, &PureFactContext::new())
        .expect("one live local cell");
    let ledger = BorrowLedger::new();
    let lender = ledger.fresh_participant().unwrap();
    let borrower = ledger.fresh_participant().unwrap();
    let opening = lend_memory(&ledger, lender, borrower, range.clone());
    let overlapping = ledger.apply(&opening.transition).unwrap();
    assert_eq!(
        backing.check_admission(&overlapping, &PureFactContext::new()),
        Err(StableViewPlanError::Borrow(BorrowRefusal::ActiveDependency)),
    );

    let other = Address::symbolic(Variable(99_100));
    let known_alias = PureFactContext::new().assume_condition_field(
        crate::kernel::StoredConditionTerm::address_equal(&range.base().clone(), &other.clone()),
        true,
    );
    let unrelated = crate::kernel::test_terms::int32_literal_range(
        Address::symbolic(Variable(99_101)),
        0u32,
        1u32,
    );
    let opening = lend_memory(&ledger, lender, borrower, unrelated);
    let unrelated = ledger.apply(&opening.transition).unwrap();
    let requirement = unrelated.memory_access_requirement(range).unwrap();
    assert_eq!(
        backing.check_admission(&unrelated, &known_alias),
        Err(StableViewPlanError::UnestablishedLocalSeparation(Box::new(
            requirement.clone(),
        ))),
    );
    let stated = known_alias.assume_proposition(requirement);
    assert!(backing.check_admission(&unrelated, &stated).is_ok());
}

/// A pointer that equals a local's address reaches that local only while the
/// range stays inside it. One past the end can be the next object.
#[test]
fn a_pointer_equal_to_a_local_is_apart_from_others_only_inside_it() {
    let x = SymbolicMemory::local_lifetime_pointer(1, "x");
    let y = SymbolicMemory::local_lifetime_pointer(2, "y");
    let pointer = Address::symbolic(Variable(90));
    let past = Address::symbolic(Variable(91));
    let memory = SymbolicMemory::new()
        .with_block(x.base.clone(), 4)
        .with_block(y.base.clone(), 4);
    let range = |base: &Address, start, end| {
        crate::kernel::test_terms::int32_literal_range(base.clone(), start, end)
    };
    let equal = |facts: PureFactContext, left: &Address, right: &Address| {
        facts.assume_condition_field(
            crate::kernel::StoredConditionTerm::address_equal(left, right),
            true,
        )
    };
    let separate =
        |left: &MemoryRange, right: &MemoryRange| crate::kernel::Proposition::ResourceSeparate {
            left: Box::new(Resource::Memory(left.clone())),
            right: Box::new(Resource::Memory(right.clone())),
        };
    let mut work = Vec::new();
    for unrelated in [4, 64, 512] {
        let mut facts = equal(PureFactContext::new(), &pointer, &x);
        facts = equal(facts, &past, &x.offset_by_bytes(4));
        for index in 0..unrelated {
            facts = equal(
                facts,
                &Address::symbolic(Variable(1_000 + 2 * index)),
                &Address::symbolic(Variable(1_001 + 2 * index)),
            );
        }
        let written = range(&y, 0, 1);
        let (_, units) = crate::instrumentation::measure_deterministic_work(|| {
            let apart = |memory: &SymbolicMemory, base: &Address, start, end| {
                memory.separates_known_locals(&separate(&written, &range(base, start, end)), &facts)
            };
            assert!(apart(&memory, &pointer, 0, 1));
            assert!(!apart(&memory, &x, 0, 1));
            assert!(!apart(&memory, &pointer, 0, 2));
            assert!(!apart(&memory, &pointer, 1, 2));
            assert!(!apart(&memory, &past, 0, 1));
            assert!(apart(&memory, &past, u32::MAX, 0));
            assert!(!apart(&memory.without_local_block(&x.base), &pointer, 0, 1));
            assert!(!memory.separates_known_locals(
                &separate(&range(&x, 0, 1), &range(&pointer, 0, 1)),
                &facts
            ));
        });
        work.push(units);
    }
    assert!(
        work.iter().all(|units| *units <= work[0] + 32),
        "reading a pointer as its local inspected unrelated equalities: {work:?}"
    );
}

/// A local owes nothing to views of the memory parameters reach, only to a view
/// of memory that may be the local itself, for as long as that view lasts.
#[test]
fn a_local_is_apart_from_what_the_parameters_reach() {
    let words = |base: Address| crate::kernel::test_terms::int32_literal_range(base, 0u32, 1u32);
    let argument = |offset| {
        words(Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::constant(offset),
        ))
    };
    let local = words(SymbolicMemory::local_lifetime_pointer(1, "l"));
    let ledger = BorrowLedger::new();
    let lender = ledger.fresh_participant().unwrap();
    let borrower = ledger.fresh_participant().unwrap();
    let lend = |ledger: &BorrowLedger, range| {
        let opening = lend_memory(ledger, lender, borrower, range);
        (ledger.apply(&opening.transition).unwrap(), opening)
    };
    let (incoming, _) = lend(&ledger, argument(0));
    let (incoming, _) = lend(&incoming, argument(64));
    assert!(incoming.writes_own_object_beside_incoming_memory(&local));
    assert!(!incoming.writes_own_object_beside_incoming_memory(&argument(128)));

    let (unknown, opening) = lend(&incoming, words(Address::symbolic(Variable(99_102))));
    assert!(!unknown.writes_own_object_beside_incoming_memory(&local));
    let returned = unknown
        .apply(
            &unknown
                .transfer(opening.root_share, borrower, lender)
                .unwrap(),
        )
        .unwrap();
    let ended = returned
        .apply(&returned.end(opening.scope, lender).unwrap())
        .unwrap();
    assert!(ended.writes_own_object_beside_incoming_memory(&local));

    let (lent, _) = lend(&incoming, local.clone());
    assert!(!lent.writes_own_object_beside_incoming_memory(&local));
}
