use super::*;
use crate::kernel::mutexes::guard_transfers::tests::transfer;

#[test]
fn helper_summary_keeps_the_selected_sibling_share_and_checked_evidence() {
    let assumptions = PureFactContext::new();
    let mutex = crate::kernel::Address::symbolic(crate::kernel::Variable(851));
    let nominal = ResourceFact::own(Resource::MutexUse(crate::kernel::MutexUseIdentity {
        mutex: mutex.clone(),
        initialization: None,
        binding: None,
        protected: None,
    }));
    let resources = ResourceContext::new().unchecked_with_fact(nominal.clone());
    let support = resources
        .unique_owned_occurrence_for_fact(&nominal)
        .unwrap()
        .0;
    let ledger = BorrowLedger::new();
    let holder = ledger.fresh_participant().unwrap();
    let (ledger, input) = ledger
        .borrowed_mutex_use_input(holder, support, mutex.clone())
        .unwrap();
    let (split, left, right) = ledger
        .split(input.usage.0.share, holder, holder, holder)
        .unwrap();
    let ledger = ledger.apply(&split).unwrap();
    let left = ledger
        .mutex_use_resource(
            MutexUseBinding(BorrowAuthorityBinding {
                share: left,
                ..input.usage.0
            }),
            holder,
        )
        .unwrap();
    let right = ledger
        .mutex_use_resource(
            MutexUseBinding(BorrowAuthorityBinding {
                share: right,
                ..input.usage.0
            }),
            holder,
        )
        .unwrap();
    let mut state = crate::kernel::ExecutionState::new();
    state.preserves_mutex_protocols = true;
    state.borrow_ledger = Some(ledger.clone());
    state.borrow_participant = Some(holder);
    state.resources = ResourceContext::new().unchecked_with_facts([left.clone(), right.clone()]);
    // Select the opposite of address lookup's candidate deliberately.
    let (selected, other) = if state.resources.mutex_use_candidate_at(&mutex) == Some(&left) {
        (right, left)
    } else {
        (left, right)
    };
    let (held, acquire_evidence) = transfer(&state, &selected, None, &assumptions).unwrap();
    assert_eq!(
        acquire_evidence.recovered_ledger_for(&ledger, holder, false),
        held.borrow_ledger
    );
    let guard = crate::kernel::mutexes::guard_resource(&held, &mutex, false).unwrap();
    assert!(transfer(&held, &other, Some(&guard), &assumptions).is_err());
    let (released, release_evidence) =
        transfer(&held, &selected, Some(&guard), &assumptions).unwrap();
    let evidence = concat_checked_borrow_evidence(&acquire_evidence, &release_evidence);
    assert!(evidence.is_valid());
    assert_eq!(
        evidence.recovered_ledger_for(&ledger, holder, false),
        released.borrow_ledger
    );
    assert_eq!(released.resources.facts(), state.resources.facts());
    let (again, _) = transfer(&released, &selected, None, &assumptions).unwrap();
    assert!(transfer(&again, &selected, Some(&guard), &assumptions).is_err());
}
