use super::*;
use crate::kernel::test_terms::root_condition as root_conditions;
use crate::kernel::test_terms::{
    int32_literal, int32_var, int32_width_range, uint64_literal, uint64_range, uint64_var,
};

fn view(base: &Address, start: u32, end: u32) -> ResourceFact {
    ResourceFact::view_memory(crate::kernel::test_terms::int32_width_range(
        base.clone(),
        start,
        end,
        1,
    ))
}

#[test]
fn checked_context_construction_attaches_address_candidates() {
    let at = |id: u64| Address::symbolic(Variable(860_000 + id));
    let empty = PureFactContext::new();
    let facts = empty
        .clone()
        .assume_condition_field(StoredConditionTerm::address_equal(&at(0), &at(1)), true)
        .assume_condition_field(StoredConditionTerm::address_equal(&at(1), &at(2)), true);
    let owner =
        ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(at(0), 0, 4, 1));
    for mode in 0..5 {
        let resources = match mode {
            0 => ResourceContext::new().try_compose_with_fact(owner.clone(), &facts),
            1 => ResourceContext::new()
                .try_compose_with_facts_delaying_normalization([owner.clone()], &facts),
            2 => ResourceContext::new()
                .try_compose_into_valid_context_delaying_normalization([owner.clone()], &facts),
            3 => ResourceContext::new()
                .try_compose_certified_group_into_valid_context_delaying_normalization(
                    [owner.clone()],
                    &facts,
                ),
            _ => Ok(ResourceContext::new_with_equalities(&facts)
                .unchecked_with_fact(owner.clone())
                .normalized(&facts)),
        }
        .unwrap();
        assert!(
            resources
                .concrete_read_entries(&at(2), 4, &facts)
                .is_some_and(|entries| entries.exact()),
            "unattached checked context: mode={mode}"
        );
        assert!(
            resources
                .concrete_write_entries(&at(2), 4, &facts)
                .is_some_and(|entries| entries.exact())
        );
        assert!(resources.permits_memory_read(&at(2), 4, &facts));
        assert!(resources.memory_write_range(&at(2), 4, &facts).is_some());
        assert!(!resources.permits_memory_read(&at(2), 4, &empty));
        assert!(!resources.permits_memory_read(&at(2), 8, &facts));
    }
}

#[test]
fn publication_in_one_branch_keeps_sibling_input_pairing() {
    for scaled in [false, true] {
        let scalar = |id: u64| int32_var(Variable(859_100 + id));
        let at = |id: u64| {
            Address::new(
                AddressBase::ExternalArgument,
                if scaled {
                    crate::kernel::test_terms::scale_int32(scalar(id), 4)
                } else {
                    AddressOffset::variable(Variable(859_100 + id))
                },
            )
        };
        let equality = |left: u64, right: u64| {
            if scaled {
                root_conditions::int32_equal(scalar(left), scalar(right))
            } else {
                StoredConditionTerm::address_offset_equal(
                    &at(left).offset.clone(),
                    &at(right).offset.clone(),
                )
            }
        };
        let parent = PureFactContext::new();
        let resources = ResourceContext::new_with_equalities(&parent).unchecked_with_fact(
            ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(at(0), 0, 4, 1)),
        );
        let first = parent.clone().assume_condition_field(equality(0, 1), true);
        let sibling = parent.clone().assume_condition_field(equality(0, 2), true);
        resources.admit_memory_input(&first);
        for (facts, alias) in [
            (&sibling, at(2)),
            (&first, at(1)),
            (&parent, at(0)),
            (&sibling, at(2)),
        ] {
            assert!(
                resources
                    .concrete_read_entries(&alias, 4, facts)
                    .is_some_and(|entries| entries.exact())
            );
            assert!(
                resources
                    .concrete_write_entries(&alias, 4, facts)
                    .is_some_and(|entries| entries.exact())
            );
            let cell = crate::kernel::test_terms::int32_width_range(alias, 0, 4, 1);
            assert_eq!(
                resources
                    .memory_fact_candidates(&cell, true, facts)
                    .entries
                    .len(),
                1
            );
        }
        assert!(!resources.permits_memory_read(&at(1), 4, &sibling));
        assert!(!resources.permits_memory_read(&at(2), 4, &first));
        assert!(!resources.permits_memory_read(&at(1), 4, &parent));
    }
}

#[test]
fn cell_index_follows_completed_pointer_reads_and_preserves_states() {
    let _session = crate::kernel::VerificationSession::enter();
    let memory = SymbolicMemory::new();
    let retained_state = crate::kernel::intern_memory(memory.clone());
    let (a, b) = (
        Address::symbolic(Variable(852_010)),
        Address::symbolic(Variable(852_011)),
    );
    let read = |address: &Address| {
        let paths = crate::kernel::eval::evaluate_memory_load_paths(
            &memory,
            address.clone(),
            ProgramType::Int64.ptr(),
            Vec::new().into(),
            Vec::new(),
            &PureFactContext::new(),
            true,
            false,
            None,
            None,
        );
        let ExpressionOutcome::Value(ProgramValue::Pointer(value)) = &paths[0].outcome else {
            panic!("pointer read")
        };
        (value.address().clone(), paths[0].facts.clone())
    };
    let (x, xf) = read(&a);
    let (y, yf) = read(&b);
    let facts = xf
        .iter()
        .chain(&yf)
        .fold(PureFactContext::new(), |context, fact| {
            context.assume_execution_pure_fact(fact)
        });
    let cell = ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
        x.clone(),
        0,
        4,
        1,
    ));
    let resources = ResourceContext::new_with_equalities(&facts).unchecked_with_fact(cell.clone());
    // A resource clone keeps its revision. The premise fork inherits
    // the registered buckets and adds the equality only on that fork.
    let sibling = resources.clone();
    resources.admit_memory_input(&facts);
    // Shifted whole cells register only their retained read-atom dependency.
    // Storage-relative names with symbolic coordinates are still outside the
    // concrete interval fragment, but exact address evidence does apply.
    let shifted =
        ResourceContext::new_with_equalities(&facts).unchecked_with_fact(ResourceFact::own_memory(
            crate::kernel::test_terms::int32_width_range(x.offset_by_bytes(8), 0, 4, 1),
        ));
    let connected = facts.clone().assume_condition_field(
        StoredConditionTerm::address_equal(&a.clone(), &b.clone()),
        true,
    );
    // No prior pointer-equality query should be needed to warm the graph.
    assert!(
        resources
            .concrete_read_entries(&y, 4, &connected)
            .unwrap()
            .exact()
    );
    assert!(resources.permits_memory_read(&y, 4, &connected));
    assert!(
        resources
            .concrete_write_entries(&y, 4, &connected)
            .unwrap()
            .exact()
    );
    assert_eq!(
        resources.memory_write_range(&y, 4, &connected),
        cell.memory_own_range()
    );
    assert!(!sibling.permits_memory_read(&y, 4, &facts));
    assert!(sibling.memory_write_range(&y, 4, &facts).is_none());
    assert!(!resources.permits_memory_read(&y.offset_by_bytes(4), 4, &connected));
    let old = Address::loaded_value(&retained_state, &a);
    assert!(
        resources
            .concrete_read_entries(&old, 4, &connected)
            .unwrap()
            .exact()
    );
    assert!(resources.permits_memory_read(&old, 4, &connected));
    assert!(
        resources
            .concrete_write_entries(&old, 4, &connected)
            .unwrap()
            .exact()
    );
    assert_eq!(
        resources.memory_write_range(&old, 4, &connected),
        cell.memory_own_range()
    );
    for value in [&y, &old] {
        let query = value.offset_by_bytes(8);
        let mut candidates = shifted
            .concrete_read_entries(&query, 4, &connected)
            .unwrap();
        assert!(candidates.exact());
        let entry = candidates.next().unwrap();
        assert_eq!(candidates.address(entry), Some(x.offset_by_bytes(8)));
        assert!(candidates.next().is_none());
        assert!(shifted.permits_memory_read(&query, 4, &connected));
        assert!(shifted.memory_write_range(&query, 4, &connected).is_some());
    }
    assert!(!shifted.permits_memory_read(&y.offset_by_bytes(8), 4, &facts));
    assert!(shifted.permits_memory_read(&old.offset_by_bytes(8), 4, &facts));
    assert!(resources.memory_write_range(&y, 5, &connected).is_none());
    let removed = resources
        .clone()
        .without_exact_representation(&cell)
        .unwrap();
    assert!(!removed.permits_memory_read(&y, 4, &connected));
    assert!(removed.memory_write_range(&y, 4, &connected).is_none());
    let restored = removed.unchecked_with_fact(cell).normalized(&connected);
    assert!(restored.permits_memory_read(&y, 4, &connected));
    assert!(restored.memory_write_range(&y, 4, &connected).is_some());
}

#[test]
fn typed_cell_candidates_follow_raw_offset_syntax_and_check_ownership() {
    let var = |id| AddressOffset::variable(Variable(id));
    let raw = AddressOffset::raw_add(var(852_022), var(852_021));
    let (owner, alias) = (
        Address::new(AddressBase::ExternalArgument, raw.clone()),
        Address::new(AddressBase::ExternalArgument, var(852_023)),
    );
    let cell =
        |base| ResourceFact::own_memory(crate::kernel::test_terms::int32_literal_range(base, 0, 1));
    let empty = PureFactContext::new();
    let resources =
        ResourceContext::new_with_equalities(&empty).unchecked_with_fact(cell(owner.clone()));
    let facts = empty.clone().assume_condition_field(
        StoredConditionTerm::address_offset_equal(&raw, &alias.offset.clone()),
        true,
    );
    assert!(
        resources
            .concrete_read_entries(&alias, 4, &facts)
            .unwrap()
            .exact()
    );
    assert!(resources.permits_memory_read(&alias, 4, &facts));
    assert!(
        resources
            .concrete_write_entries(&alias, 4, &facts)
            .unwrap()
            .exact()
    );
    assert_eq!(
        resources.memory_write_range(&alias, 4, &facts),
        cell(owner.clone()).memory_own_range()
    );
    let entries = resources
        .memory_fact_candidates(cell(alias.clone()).memory_range().unwrap(), true, &facts)
        .entries;
    assert_eq!(entries.len(), 1);
    assert!(
        resources
            .clone()
            .without_fact_incrementally(&cell(alias.clone()), &facts)
            .is_some()
    );
    assert!(
        resources
            .clone()
            .without_fact_incrementally(&cell(alias.clone()), &empty)
            .is_none()
    );
    let view_only =
        ResourceContext::new_with_equalities(&facts).unchecked_with_fact(view(&owner, 0, 4));
    assert!(view_only.permits_memory_read(&alias, 4, &facts));
    assert!(view_only.memory_write_range(&alias, 4, &facts).is_none());
    assert!(
        view_only
            .without_fact_incrementally(&cell(alias), &facts)
            .is_none()
    );
}

#[test]
fn exact_address_classes_survive_unraisable_affine_shifts() {
    let owner = Address::symbolic(Variable(855_000));
    let alias = Address::symbolic(Variable(855_001));
    let x = AddressOffset::variable(Variable(855_002));
    let displaced = alias.with_offset(AddressOffset::raw_add(x.clone(), x));
    let empty = PureFactContext::new();
    let resources =
        ResourceContext::new_with_equalities(&empty).unchecked_with_fact(view(&owner, 0, 4));
    // Keep the alias block representative so the indexed owner must move
    // by 2*x, which AffineOffset::to_offset_term does not spell.
    let mut facts = empty;
    for i in 3..8 {
        facts = facts.assume_condition_field(
            StoredConditionTerm::address_equal(
                &alias.clone(),
                &Address::symbolic(Variable(855_000 + i)),
            ),
            true,
        );
    }
    facts = facts.assume_condition_field(
        StoredConditionTerm::address_equal(&owner.clone(), &displaced.clone()),
        true,
    );
    assert!(facts.equality_graph.are_equal(&owner, &displaced));
    let mut candidates = resources
        .concrete_read_entries(&displaced, 4, &facts)
        .expect("exact address equality does not require spelling an affine displacement");
    let entry = candidates.next().expect("retained supplier");
    assert_eq!(candidates.address(entry), Some(owner.clone()));
    assert!(resources.permits_memory_read(&displaced, 4, &facts));
    // A nearby address has no exact class witness; an unraisable coordinate
    // cannot turn the interval classifier's unknown into a decisive miss.
    assert!(
        resources
            .concrete_read_entries(&displaced.offset_by_bytes(8), 4, &facts)
            .is_none()
    );
}

#[test]
fn offset_equalities_update_already_indexed_cells() {
    let at = |variable| {
        Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::variable(Variable(variable)),
        )
    };
    let (owner, alias) = (at(852_000), at(852_001));
    let empty = PureFactContext::new();
    let resources =
        ResourceContext::new_with_equalities(&empty).unchecked_with_fact(view(&owner, 0, 4));
    let facts = empty.clone().assume_condition_field(
        StoredConditionTerm::address_offset_equal(&owner.offset.clone(), &alias.offset.clone()),
        true,
    );
    assert!(facts.equality_graph.are_equal(&owner, &alias));
    assert!(
        resources.concrete_read_entries(&alias, 4, &facts).is_some(),
        "a graph equality must reach the cell index"
    );
    assert!(resources.permits_memory_read(&alias, 4, &facts));
    assert!(!resources.permits_memory_read(&alias, 4, &empty));
}

#[test]
fn whole_cell_hits_remain_indexed_beside_other_read_shapes() {
    let at = |id: u64| {
        Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::variable(Variable(857_000 + id)),
        )
    };
    let owner = at(0);
    let alias = at(1);
    let empty = PureFactContext::new();
    let resources = ResourceContext::new_with_equalities(&empty)
        .unchecked_with_fact(view(&owner, 0, 4))
        .unchecked_with_fact(view(&at(2), 0, 8))
        .unchecked_with_fact(ResourceFact::view_memory(int32_width_range(
            at(3),
            int32_literal(0),
            int32_var(Variable(857_100)),
            1,
        )));
    let facts = empty.assume_condition_field(
        StoredConditionTerm::address_offset_equal(&owner.offset.clone(), &alias.offset.clone()),
        true,
    );
    let candidates = resources
        .concrete_read_entries(&alias, 4, &facts)
        .expect("unrelated read shapes must not disable a known cell match");
    assert!(candidates.exact());
    assert_eq!(candidates.count(), 1);
    assert!(resources.permits_memory_read(&alias, 4, &facts));
    assert!(!resources.permits_memory_read(&alias, 8, &facts));
}

#[test]
fn cell_footprints_follow_merges_removals_and_normalization() {
    let at = |id: u64| {
        Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::variable(Variable(858_000 + id)),
        )
    };
    let (owner, alias) = (at(0), at(1));
    let (short, long) = (view(&owner, 0, 4), view(&alias, 0, 8));
    let zero = ResourceFact::Own(
        Resource::Memory(crate::kernel::test_terms::int32_width_range(
            owner.clone(),
            0,
            12,
            1,
        )),
        Box::new(crate::kernel::test_terms::stored(
            crate::kernel::test_terms::int32_literal(0),
        )),
    );
    let empty = PureFactContext::new();
    let resources = ResourceContext::new_with_equalities(&empty)
        .unchecked_with_fact(short.clone())
        .unchecked_with_fact(long.clone())
        .unchecked_with_fact(zero);
    let sibling = resources.clone();
    let facts = empty.clone().assume_condition_field(
        StoredConditionTerm::address_offset_equal(&owner.offset.clone(), &alias.offset.clone()),
        true,
    );
    resources.admit_memory_input(&facts);
    for bytes in [4, 8] {
        let candidates = resources
            .concrete_read_entries(&alias, bytes, &facts)
            .unwrap();
        assert!(candidates.exact());
        assert_eq!(candidates.count(), 1);
        assert!(resources.permits_memory_read(&owner, bytes, &facts));
    }
    assert!(!sibling.permits_memory_read(&owner, 8, &empty));
    assert!(!resources.permits_memory_read(&owner, 12, &facts));
    let removed = resources
        .fork_with_equalities(&facts)
        .without_exact_representation(&short)
        .unwrap();
    // Removing the whole-cell counterpart prunes its size-4 payload. The
    // remaining longer view supplies an indexed partial-read candidate.
    let partial = removed.concrete_read_entries(&alias, 4, &facts).unwrap();
    assert!(!partial.exact());
    assert_eq!(partial.count(), 1);
    assert!(removed.permits_memory_read(&alias, 4, &facts));
    assert!(
        removed
            .concrete_read_entries(&alias, 8, &facts)
            .unwrap()
            .exact()
    );
    let empty_cells = removed.without_exact_representation(&long).unwrap();
    assert!(!empty_cells.permits_memory_read(&alias, 4, &facts));
    let restored = empty_cells.unchecked_with_fact(short).normalized(&facts);
    assert!(
        restored
            .concrete_read_entries(&alias, 4, &facts)
            .unwrap()
            .exact()
    );
    assert!(restored.permits_memory_read(&alias, 4, &facts));
    assert!(!restored.permits_memory_read(&alias, 8, &facts));
}

#[test]
fn logical_pointer_reads_reach_resource_index_without_equality_warmup() {
    let _session = crate::kernel::VerificationSession::enter();
    let logical_pointer_read =
        |memory: &SymbolicMemory, address: &Address, context: &PureFactContext| {
            let paths = crate::kernel::eval::evaluate_logical_memory_load_paths(
                memory,
                address.clone(),
                ProgramType::Int64.ptr(),
                Vec::new().into(),
                Vec::new(),
                context,
            );
            let [path] = paths.as_slice() else {
                panic!("one logical read")
            };
            // A read may carry its own read equation; nothing else.
            assert!(
                path.facts
                    .iter()
                    .all(|fact| fact.is_logical_read_equation())
            );
            assert!(path.obligations.is_empty());
            let ExpressionOutcome::Value(ProgramValue::Pointer(value)) = &path.outcome else {
                panic!("pointer read")
            };
            value.address().clone()
        };
    let memory = SymbolicMemory::new();
    let a = Address::symbolic(Variable(92_250));
    let b = Address::symbolic(Variable(92_251));
    let before = PureFactContext::new();
    let x = logical_pointer_read(&memory, &a, &before);
    let y = logical_pointer_read(&memory, &b, &before);
    let owner = ResourceContext::new_with_equalities(&before).unchecked_with_fact(
        ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(x, 0, 4, 1)),
    );
    let sibling = before.clone();
    let branch = before.clone().assume_condition_field(
        StoredConditionTerm::address_equal(&a.clone(), &b.clone()),
        true,
    );
    // Ask the resource index first, without warming pointer equality or
    // invoking a spelling fallback. Producer definitions are term metadata.
    assert!(
        owner
            .concrete_read_entries(&y, 4, &branch)
            .is_some_and(|entries| entries.exact())
    );
    assert!(
        owner
            .concrete_write_entries(&y, 4, &branch)
            .is_some_and(|entries| entries.exact())
    );
    assert!(owner.permits_memory_read(&y, 4, &branch));
    assert!(owner.memory_write_range(&y, 4, &branch).is_some());
    assert!(!owner.permits_memory_read(&y, 4, &sibling));
    assert!(!owner.permits_memory_read(&y.offset_by_bytes(4), 4, &branch));
    assert!(owner.memory_write_range(&y, 5, &branch).is_none());
    let later = memory.store(a, ProgramValue::typed_pointer(b, ProgramType::Int64.ptr()));
    let z = logical_pointer_read(&later, &Address::symbolic(Variable(92_251)), &branch);
    assert!(!owner.permits_memory_read(&z, 4, &branch));
}

#[test]
fn interval_candidates_ignore_unrelated_scalar_equalities() {
    let base = Address::symbolic(Variable(895_000));
    let facts = PureFactContext::new().assume_condition_field(
        root_conditions::int32_equal(int32_var(Variable(895_001)), int32_var(Variable(895_002))),
        true,
    );
    let resources =
        ResourceContext::new_with_equalities(&facts).unchecked_with_fact(view(&base, 0, 32));
    let query = base.offset_by_bytes(8);
    let mut candidates = resources
        .concrete_read_entries(&query, 4, &facts)
        .expect("unrelated scalar aliases must not disable a complete interval fragment");
    assert!(!candidates.exact());
    assert!(candidates.next().is_some());
    assert!(candidates.next().is_none());
    assert!(resources.permits_memory_read(&query, 4, &facts));
}

#[test]
fn interval_candidates_follow_loaded_pointer_origins_without_spelling_retry() {
    let a = Address::symbolic(Variable(895_010));
    let b = Address::symbolic(Variable(895_011));
    let retained_state = crate::kernel::intern_memory(SymbolicMemory::new());
    let x = Address::loaded_value(&retained_state, &a);
    let y = Address::loaded_value(&retained_state, &b);
    let initial = PureFactContext::new();
    let resources = ResourceContext::new_with_equalities(&initial).unchecked_with_fact(
        ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
            x.clone(),
            0,
            32,
            1,
        )),
    );
    let connected = initial
        .clone()
        .assume_condition_field(StoredConditionTerm::address_equal(&a, &b), true);
    let query = y.offset_by_bytes(8);
    let mut candidates = resources
        .concrete_read_entries(&query, 4, &connected)
        .expect("retained loaded-pointer origins must use the complete interval fragment");
    assert!(!candidates.exact());
    assert!(candidates.next().is_some());
    assert!(candidates.next().is_none());
    assert!(resources.permits_memory_read(&query, 4, &connected));
    assert!(!resources.permits_memory_read(&query, 4, &initial));
    assert!(
        resources
            .memory_write_range(&query, 4, &connected)
            .is_some()
    );
    assert!(resources.memory_write_range(&query, 4, &initial).is_none());
    for start in [0u32, 8] {
        let required = ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
            if start == 0 { query.clone() } else { y.clone() },
            start,
            start + 4,
            1,
        ));
        assert!(
            resources
                .directly_supporting_owned_entry(&required, &connected)
                .is_some(),
            "ownership support must use the candidate's retained graph alignment"
        );
        assert!(
            resources
                .directly_supporting_owned_entry(&required, &initial)
                .is_none()
        );
    }
    assert!(!resources.permits_memory_read(&y.offset_by_bytes(30), 4, &connected));
    assert!(
        resources
            .memory_write_range(&y.offset_by_bytes(30), 4, &connected)
            .is_none()
    );
}

#[test]
fn interval_completeness_is_local_and_follows_late_offset_dependencies() {
    let base = Address::symbolic(Variable(895_020));
    let other = Address::symbolic(Variable(895_021));
    let offset = AddressOffset::variable(Variable(895_022));
    let initial = PureFactContext::new();
    let resources = ResourceContext::new_with_equalities(&initial)
        .unchecked_with_fact(view(&base, 0, 32))
        .unchecked_with_fact(view(&other, 0, 32));
    // Register an offset dependency before its later merge. It must taint
    // only this block, including existing interval payloads in the fork.
    let _ = resources.concrete_read_entries(&base.with_offset(offset.clone()), 4, &initial);
    let connected = initial.clone().assume_condition_field(
        StoredConditionTerm::address_equal(&base.with_offset(offset), &base.offset_by_bytes(8)),
        true,
    );
    assert_eq!(
        resources
            .concrete_read_entries(&base.offset_by_bytes(12), 4, &connected)
            .expect("retained interval hit survives incomplete coverage")
            .count(),
        1
    );
    assert!(
        resources
            .concrete_read_entries(&base.offset_by_bytes(48), 4, &connected)
            .is_none()
    );
    assert_eq!(
        resources
            .concrete_read_entries(&base.offset_by_bytes(48), 4, &initial)
            .expect("complete concrete miss")
            .count(),
        0
    );
    assert!(
        resources
            .concrete_read_entries(&other.offset_by_bytes(12), 4, &connected)
            .is_some()
    );
    assert!(
        resources
            .concrete_read_entries(&base.offset_by_bytes(12), 4, &initial)
            .is_some()
    );
    // Unknown interval completeness does not erase checked exact evidence.
    let exact = resources
        .fork_with_equalities(&connected)
        .unchecked_with_fact(view(&base, 40, 44));
    assert!(
        exact
            .concrete_read_entries(&base.offset_by_bytes(40), 4, &connected)
            .is_some_and(|entries| entries.exact())
    );
}

#[test]
fn interval_alignment_retains_query_and_occurrence_checkpoint() {
    let base = Address::symbolic(Variable(895_040));
    let alias = Address::symbolic(Variable(895_041));
    let empty = PureFactContext::new();
    let facts = empty.clone().assume_condition_field(
        StoredConditionTerm::address_equal(&base.clone(), &alias.clone()),
        true,
    );
    let cell = view(&base, 0, 4);
    let resources = ResourceContext::new_with_equalities(&empty).unchecked_with_fact(cell.clone());
    let mut candidates = resources.concrete_read_entries(&alias, 4, &facts).unwrap();
    let entry = candidates.next().unwrap();
    // Removal changes the live fork, not retained evidence or occurrence IDs.
    let removed = resources
        .clone()
        .without_exact_representation(&cell)
        .unwrap();
    assert_eq!(candidates.address(entry), Some(base.clone()));
    assert!(!removed.permits_memory_read(&alias, 4, &facts));
    assert!(!resources.permits_memory_read(&alias, 4, &empty));
    assert!(!resources.permits_memory_read(&alias, 5, &facts));
    assert!(resources.memory_write_range(&alias, 4, &facts).is_none());
}

#[test]
fn unpublished_loaded_intervals_do_not_claim_complete_supplier_coverage() {
    let a = Address::symbolic(Variable(895_060));
    let b = Address::symbolic(Variable(895_061));
    let memory = crate::kernel::intern_memory(SymbolicMemory::new());
    let x = Address::loaded_value(&memory, &a);
    let y = Address::loaded_value(&memory, &b);
    let facts = PureFactContext::new()
        .assume_condition_field(StoredConditionTerm::address_equal(&a, &b), true);
    // The raw structural root has not registered x's defining load. A short
    // unrelated entry under y must not turn a missing supplier into a denial.
    let views = [view(&x, 0, 32), view(&y, 0, 4)];
    let resources = ResourceContext::new().unchecked_with_facts(views.clone());
    let query = y.offset_by_bytes(8);
    assert!(resources.concrete_read_entries(&query, 4, &facts).is_none());
    let resources = ResourceContext::new_with_equalities(&facts).unchecked_with_facts(views);
    assert!(resources.concrete_read_entries(&query, 4, &facts).is_some());
    assert!(resources.permits_memory_read(&query, 4, &facts));
}

#[test]
fn sole_symbolic_write_owner_preserves_bounds_authority_and_forks() {
    let base = Address::symbolic(Variable(961_100));
    let alias = Address::symbolic(Variable(961_101));
    let i = int32_var(Variable(961_102));
    let n = int32_var(Variable(961_103));
    let empty = PureFactContext::new();
    let range = int32_width_range(base.clone(), int32_literal(1), n.clone(), 1);
    let owner = ResourceFact::own_memory(range.clone());
    let resources = ResourceContext::new_with_equalities(&empty)
        .unchecked_with_fact(ResourceFact::view_memory(range.clone()))
        .unchecked_with_fact(owner.clone());
    resources.admit_memory_input(&empty);
    let bounds = empty
        .clone()
        .assume_condition_field(
            root_conditions::signed_less_equal(int32_literal(1), i.clone()),
            true,
        )
        .assume_condition_field(
            root_conditions::signed_less_than(i.clone(), n.clone()),
            true,
        );
    let facts = bounds.clone().assume_condition_field(
        StoredConditionTerm::address_equal(&base.clone(), &alias.clone()),
        true,
    );
    let query = alias.offset_by_elements(crate::kernel::MachineOperandView::Shared(&i), 1);
    assert_eq!(
        resources.memory_write_range(&query, 1, &facts),
        Some(&range)
    );
    assert!(resources.memory_write_range(&query, 1, &bounds).is_none());
    assert!(resources.memory_write_range(&base, 1, &facts).is_none());
    assert!(
        resources
            .memory_write_range(
                &alias.offset_by_elements(crate::kernel::MachineOperandView::Shared(&n), 1),
                1,
                &facts
            )
            .is_none()
    );
    assert!(resources.memory_write_range(&query, 2, &facts).is_none());
    let no_bounds = empty.clone().assume_condition_field(
        StoredConditionTerm::address_equal(&base.clone(), &alias.clone()),
        true,
    );
    assert!(
        resources
            .memory_write_range(&query, 1, &no_bounds)
            .is_none()
    );
    let views = resources
        .clone()
        .without_exact_representation(&owner)
        .unwrap();
    views.publish_memory_changes_from(&resources, &facts);
    assert!(views.memory_write_range(&query, 1, &facts).is_none());
    for quantity in [0u32, u32::MAX] {
        let invalid = views.clone().unchecked_with_fact(ResourceFact::Own(
            Resource::Memory(range.clone()),
            Box::new(quantity.into()),
        ));
        invalid.publish_memory_changes_from(&views, &facts);
        assert!(invalid.memory_write_range(&query, 1, &facts).is_none());
    }
    // Both occurrences must follow the late class merge. Selection reports
    // unknown rather than trying owners until one happens to cover the query.
    let second = ResourceFact::own_memory(MemoryRange::new_with_element_width(
        alias,
        &crate::kernel::test_terms::int32_literal(0),
        range.int32_stored_bounds().unwrap()[1].operand_root(),
        1,
    ));
    let ambiguous = resources.clone().unchecked_with_fact(second.clone());
    ambiguous.publish_memory_changes_from(&resources, &facts);
    assert!(ambiguous.write_access(&query, 1, &facts).is_none());
    let restored = ambiguous.without_exact_representation(&second).unwrap();
    restored.publish_memory_changes_from(&resources, &facts);
    assert_eq!(restored.memory_write_range(&query, 1, &facts), Some(&range));
    assert_eq!(
        resources.memory_write_range(&query, 1, &facts),
        Some(&range)
    );
}

#[test]
fn memory_support_returns_retained_occurrences_through_transitive_aliases() {
    let p = Address::symbolic(Variable(974_000));
    let q = Address::symbolic(Variable(974_001));
    let r = Address::symbolic(Variable(974_002));
    let empty = PureFactContext::new();
    let facts = empty
        .clone()
        .assume_condition_field(
            StoredConditionTerm::address_equal(&p.clone(), &q.clone()),
            true,
        )
        .assume_condition_field(StoredConditionTerm::address_equal(&q, &r.clone()), true);
    let owner = ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(p, 0, 8, 1));
    let resources = ResourceContext::new_with_equalities(&empty).unchecked_with_fact(owner.clone());
    let required = view(&r, 2, 4);
    assert_eq!(
        resources.directly_supporting_fact(&required, &facts),
        Some(&owner)
    );
    let support = resources
        .directly_supporting_owned_entry(&required, &facts)
        .unwrap();
    assert_eq!(support.0, resources.occurrences_for_fact(&owner)[0]);
    assert_eq!(support.1, &owner);
    assert!(
        resources
            .directly_supporting_fact(&required, &empty)
            .is_none()
    );
}

#[test]
fn indexed_memory_support_never_promotes_zero_quantity() {
    let p = Address::symbolic(Variable(976_000));
    let facts = PureFactContext::new();
    let range = crate::kernel::test_terms::int32_width_range(p, 0, 4, 1);
    let owner = ResourceFact::own_memory(range.clone());
    let zero = ResourceFact::Own(Resource::Memory(range), Box::new(0u32.into()));
    let resources = ResourceContext::new_with_equalities(&facts).unchecked_with_fact(zero);
    assert!(!resources.satisfies_fact(&owner, &facts));
    assert!(resources.directly_supporting_fact(&owner, &facts).is_none());
    assert!(
        resources
            .directly_supporting_owned_entry(&owner, &facts)
            .is_none()
    );
    let view = ResourceFact::view_memory(owner.memory_own_range().unwrap().clone());
    assert!(
        resources
            .directly_supporting_owned_entry(&view, &facts)
            .is_none()
    );
    assert!(
        resources
            .directly_supporting_owned_entry_ignoring_separation(&view, &facts)
            .is_none()
    );
    assert!(
        resources
            .without_fact_incrementally(&owner, &facts)
            .is_none()
    );
}

#[test]
fn constant_consumption_refuses_nonpositive_whole_and_fragment_suppliers() {
    let p = Address::symbolic(Variable(976_100));
    let facts = PureFactContext::new();
    let own = |start: u32, end: u32, quantity: u32| {
        ResourceFact::Own(
            Resource::Memory(crate::kernel::test_terms::int32_width_range(
                p.clone(),
                start,
                end,
                1,
            )),
            Box::new(quantity.into()),
        )
    };
    for quantity in [0, u32::MAX] {
        for pieces in [
            vec![own(0, 8, quantity)],
            vec![own(0, 2, 1), own(2, 8, quantity)],
        ] {
            let context =
                ResourceContext::new_with_equalities(&facts).unchecked_with_facts(pieces.clone());
            for required in [own(0, 8, 1), own(0, 4, 1)] {
                assert!(
                    context
                        .clone()
                        .without_fact_incrementally(&required, &facts)
                        .is_none()
                );
            }
            for piece in &pieces {
                assert!(context.contains_exact_representation(piece));
            }
        }
    }
    let context = ResourceContext::new_with_equalities(&facts)
        .unchecked_with_facts([own(0, 2, 1), own(2, 8, 1)]);
    assert!(
        context
            .without_fact_incrementally(&own(0, 8, 1), &facts)
            .is_some()
    );
}

#[test]
fn fragment_coordinate_residues_do_not_establish_wide_pointer_adjacency() {
    let p = Address::symbolic(Variable(979_000));
    let positive = p.with_offset(AddressOffset::constant(i64::from(i32::MAX)));
    let negative = p.with_offset(AddressOffset::constant(i64::from(i32::MIN)));
    let own = |base, end: u32| {
        ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
            base, 0, end, 1,
        ))
    };
    let facts = PureFactContext::new();
    let resources = ResourceContext::new_with_equalities(&facts)
        .unchecked_with_fact(own(positive.clone(), 1))
        .unchecked_with_fact(own(negative, 1));
    let required = own(positive, 2);
    // The first piece's end has INT32_MIN's residue, but its true byte
    // address is 2^31. The negative piece cannot fill the adjacent byte.
    assert!(!resources.satisfies_fact(&required, &facts));
    assert!(
        resources
            .without_fact_incrementally(&required, &facts)
            .is_none()
    );
}

#[test]
fn storage_ownership_follows_transitive_address_equality() {
    let base = Address::symbolic(Variable(894_000));
    let alias = Address::symbolic(Variable(894_001));
    let last = Address::symbolic(Variable(894_002));
    let empty = PureFactContext::new();
    let resources =
        ResourceContext::new_with_equalities(&empty).unchecked_with_fact(ResourceFact::own_memory(
            crate::kernel::test_terms::int32_width_range(base.clone(), 0, 48, 1),
        ));
    let facts = empty
        .clone()
        .assume_condition_field(
            StoredConditionTerm::address_equal(&base.clone(), &alias.clone()),
            true,
        )
        .assume_condition_field(
            StoredConditionTerm::address_equal(&alias, &last.clone()),
            true,
        );
    assert!(resources.owns_storage_access(&last.offset_by_bytes(8), 40, &facts));
    assert!(!resources.owns_storage_access(&last.offset_by_bytes(9), 40, &facts));
    assert!(!resources.owns_storage_access(&last, 40, &empty));
    assert!(
        !ResourceContext::new_with_equalities(&facts)
            .unchecked_with_fact(view(&base, 0, 48))
            .owns_storage_access(&last, 40, &facts)
    );
}

#[test]
fn object_evidence_uses_provenance_classes_and_live_nonempty_occurrences() {
    let external = |id: u64| {
        Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::variable(Variable(898_000 + id)),
        )
    };
    let source = external(0);
    let target = external(1);
    let empty = PureFactContext::new();
    let fact = view(&source, 0, 4);
    let resources = ResourceContext::new_with_equalities(&empty).unchecked_with_fact(fact.clone());
    let address_only = empty.clone().assume_condition_field(
        StoredConditionTerm::address_equal(&source.clone(), &target.clone()),
        true,
    );
    assert!(
        resources
            .memory_object_evidence(&target, &address_only)
            .is_none()
    );
    let shared_object = address_only.assume_condition_field(
        StoredConditionTerm::address_equal(&source.object_identity(), &target.object_identity()),
        true,
    );
    assert_eq!(
        resources.memory_object_evidence(&target, &shared_object),
        Some(&fact)
    );
    assert!(resources.memory_object_evidence(&target, &empty).is_none());
    assert_eq!(
        resources.memory_object_evidence(&source.offset_by_bytes(100), &empty),
        Some(&fact)
    );
    assert!(!resources.owns_storage_access(&source, 4, &empty));
    let owner = ResourceFact::own_memory(fact.memory_range().unwrap().clone());
    let owned = ResourceContext::new_with_equalities(&empty).unchecked_with_fact(owner.clone());
    let gone = owned
        .clone()
        .without_fact_incrementally(&owner, &empty)
        .unwrap();
    assert!(gone.memory_object_evidence(&source, &empty).is_none());
    assert_eq!(owned.memory_object_evidence(&source, &empty), Some(&owner));
    for fact in [
        view(&source, 0, 0),
        ResourceFact::own_quantity(
            Resource::Memory(crate::kernel::test_terms::int32_width_range(
                source.clone(),
                0,
                4,
                1,
            )),
            0u32,
        ),
    ] {
        assert!(
            ResourceContext::new_with_equalities(&empty)
                .unchecked_with_fact(fact)
                .memory_object_evidence(&source, &empty)
                .is_none()
        );
    }
}

// A read congruence learned through whole offsets must reach ownership's
// incremental class index, not just return true from an equality query.
#[test]
fn typed_read_congruence_publishes_late_ownership_class_updates() {
    let memory = crate::kernel::intern_memory(SymbolicMemory::new());
    let p = Address::new(
        AddressBase::ExternalArgument,
        AddressOffset::variable(Variable(998_001)),
    );
    let q = Address::new(
        AddressBase::ExternalArgument,
        AddressOffset::variable(Variable(998_002)),
    );
    let x = Address::loaded_value(&memory, &p);
    let y = Address::loaded_value(&memory, &q);
    let empty = PureFactContext::new();
    let resources =
        ResourceContext::new_with_equalities(&empty).unchecked_with_fact(view(&x, 0, 32));
    assert!(!resources.permits_memory_read(&y.offset_by_bytes(8), 4, &empty));
    let joined = empty.clone().assume_condition_field(
        StoredConditionTerm::address_offset_equal(&p.offset.clone(), &q.offset.clone()),
        true,
    );
    assert!(resources.permits_memory_read(&y.offset_by_bytes(8), 4, &joined));
    assert!(!resources.permits_memory_read(&y.offset_by_bytes(30), 4, &joined));
    assert!(!resources.permits_memory_read(&y.offset_by_bytes(8), 4, &empty));
}

#[test]
fn symbolic_owned_suffix_start_checks_bounds_and_retained_authority() {
    let base = Address::symbolic(Variable(989_000));
    let split = uint64_var(Variable(989_001));
    let empty = PureFactContext::new();
    let prefix = uint64_range(base.clone(), uint64_literal(0), split.clone(), 1);
    let suffix = uint64_range(base.clone(), split.clone(), uint64_literal(32), 1);
    let owner = ResourceFact::own_memory(suffix.clone());
    let resources = ResourceContext::new_with_equalities(&empty)
        .unchecked_with_fact(ResourceFact::own_memory(prefix))
        .unchecked_with_fact(ResourceFact::view_memory(suffix.clone()))
        .unchecked_with_fact(owner.clone());
    resources.admit_memory_input(&empty);
    let facts = empty.clone().assume_condition_field(
        root_conditions::uint64_less_than(split.clone(), uint64_literal(32)),
        true,
    );
    let query = suffix.start_pointer();
    assert_eq!(
        resources.memory_write_range(&query, 1, &facts),
        Some(&suffix)
    );
    assert!(resources.memory_write_range(&query, 1, &empty).is_none());
    assert!(resources.memory_write_range(&query, 2, &facts).is_none());
    assert!(
        resources
            .memory_write_range(
                &uint64_range(base, uint64_literal(32), uint64_literal(33), 1).start_pointer(),
                1,
                &facts
            )
            .is_none()
    );
    let removed = resources
        .clone()
        .without_exact_representation(&owner)
        .unwrap();
    assert!(removed.memory_write_range(&query, 1, &facts).is_none());
    assert_eq!(
        resources.memory_write_range(&query, 1, &facts),
        Some(&suffix)
    );
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/primitives/memory_equality_index/cell_tests.rs");
}

#[test]
fn captured_empty_caller_does_not_inherit_opening_equalities() {
    let base = Address::symbolic(Variable(987_800));
    let alias = Address::symbolic(Variable(987_801));
    let caller = PureFactContext::new().assume_condition_field(
        StoredConditionTerm::address_equal(
            &Address::symbolic(Variable(987_802)),
            &Address::symbolic(Variable(987_803)),
        ),
        true,
    );
    let opening = caller.clone().assume_condition_field(
        StoredConditionTerm::address_equal(&base.clone(), &alias.clone()),
        true,
    );
    let owner = ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
        base.clone(),
        0,
        4,
        1,
    ));
    let required = ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
        alias.clone(),
        0,
        4,
        1,
    ));
    let resources = ResourceContext::new();
    resources.capture_empty_memory_input(&caller);
    resources.admit_memory_input(&opening);
    let resources = resources
        .try_compose_into_valid_context_delaying_normalization(
            [
                owner,
                ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
                    base.offset_by_bytes(8),
                    0,
                    4,
                    1,
                )),
            ],
            &opening,
        )
        .unwrap();
    assert!(
        resources
            .clone()
            .without_fact_incrementally(&required, &caller)
            .is_none()
    );
    assert!(!caller.pointers_known_equal(&base, &alias));
    assert!(
        resources
            .without_fact_incrementally(&required, &opening)
            .is_some()
    );
}

#[test]
fn a_different_owned_field_does_not_hide_the_selected_read_view() {
    let facts = PureFactContext::new();
    let base = Address::symbolic(Variable(965_000));
    let resources = ResourceContext::new_with_equalities(&facts)
        .unchecked_with_fact(view(&base, 0, 8))
        .unchecked_with_fact(ResourceFact::own_memory(
            crate::kernel::test_terms::int32_width_range(base.clone(), 8, 24, 1),
        ));
    assert!(resources.permits_memory_read(&base, 4, &facts));
    assert!(resources.memory_write_range(&base, 4, &facts).is_none());
    assert!(
        resources
            .memory_write_range(&base.offset_by_bytes(8), 4, &facts)
            .is_some()
    );
}

#[test]
fn native_fragment_consumption_preserves_large_bounds_and_residuals() {
    let _session = crate::kernel::VerificationSession::enter();
    let facts = PureFactContext::new();
    let p = Address::symbolic(Variable(976_190));
    let own = |start, end| {
        ResourceFact::own_memory(uint64_range(
            p.clone(),
            uint64_literal(start),
            uint64_literal(end),
            4,
        ))
    };
    // Both the absolute coordinate and one consumed piece exceed 32 bits.
    let start = (1u64 << 32) + 8;
    let middle = start + (1u64 << 31);
    let end = middle + 8;
    let first = own(start - 1, middle);
    let second = own(middle, end + 1);
    let context = ResourceContext::new_with_equalities(&facts)
        .unchecked_with_facts([first.clone(), second.clone()]);
    context.admit_memory_input(&facts);
    assert!(context.satisfies_fact(&own(start, end), &facts));
    let remaining = context
        .clone()
        .without_fact_incrementally(&own(start, end), &facts)
        .unwrap();
    assert!(remaining.satisfies_fact(&own(start - 1, start), &facts));
    assert!(remaining.satisfies_fact(&own(end, end + 1), &facts));
    assert!(!remaining.satisfies_fact(&own(start, start + 1), &facts));
    assert!(context.contains_exact_representation(&first));
    assert!(context.contains_exact_representation(&second));
}

#[test]
fn native_fragment_consumption_refuses_gaps_views_and_nonpositive_ownership() {
    let _session = crate::kernel::VerificationSession::enter();
    let facts = PureFactContext::new();
    let p = Address::symbolic(Variable(976_191));
    let range = |start, end| uint64_range(p.clone(), uint64_literal(start), uint64_literal(end), 4);
    let own = |start, end| ResourceFact::own_memory(range(start, end));
    let required = own(0, 8);
    for bad in [
        own(3, 8),
        ResourceFact::view_memory(range(2, 8)),
        ResourceFact::Own(Resource::Memory(range(2, 8)), Box::new(0u32.into())),
        ResourceFact::Own(Resource::Memory(range(2, 8)), Box::new(u32::MAX.into())),
    ] {
        let context = ResourceContext::new_with_equalities(&facts)
            .unchecked_with_facts([own(0, 2), bad.clone()]);
        context.admit_memory_input(&facts);
        assert!(!context.satisfies_fact(&required, &facts));
        assert!(
            context
                .clone()
                .without_fact_incrementally(&required, &facts)
                .is_none()
        );
        assert!(context.contains_exact_representation(&own(0, 2)));
        assert!(context.contains_exact_representation(&bad));
    }
    // A native endpoint must not wrap to its 32-bit residue.
    let context = ResourceContext::new_with_equalities(&facts).unchecked_with_fact(own(0, 8));
    assert!(
        context
            .without_fact_incrementally(&own(0, (1u64 << 32) + 8), &facts)
            .is_none()
    );
}

#[test]
fn native_fragment_consumption_checks_each_typed_provenance() {
    let _session = crate::kernel::VerificationSession::enter();
    let p = Address::symbolic(Variable(976_192));
    let other = Address::symbolic(Variable(976_193));
    let range = |start, end| uint64_range(p.clone(), uint64_literal(start), uint64_literal(end), 4);
    let facts = PureFactContext::new();
    let required = ResourceFact::own_memory(range(0, 8).with_typed_carrier());
    for wrong in [false, true] {
        let second = ResourceFact::own_memory(range(2, 8).with_provenance(if wrong {
            other.clone()
        } else {
            p.clone()
        }));
        let first = ResourceFact::own_memory(range(0, 2));
        let context = ResourceContext::new_with_equalities(&facts)
            .unchecked_with_facts([first.clone(), second.clone()]);
        context.admit_memory_input(&facts);
        assert_eq!(context.satisfies_fact(&required, &facts), !wrong);
        assert_eq!(
            context
                .clone()
                .without_fact_incrementally(&required, &facts)
                .is_some(),
            !wrong
        );
        assert!(context.contains_exact_representation(&first));
        assert!(context.contains_exact_representation(&second));
    }
}

#[test]
fn symbolic_ownership_queries_preserve_authority_checks_and_branches() {
    ownership_queries_preserve_authority_checks_and_branches(true);
}

#[test]
fn constant_ownership_queries_preserve_authority_checks_and_branches() {
    ownership_queries_preserve_authority_checks_and_branches(false);
}

fn ownership_queries_preserve_authority_checks_and_branches(symbolic: bool) {
    for native in [false, true] {
        for case in [
            "owned",
            "gap",
            "overlap",
            "view",
            "zero",
            "negative",
            "provenance",
        ] {
            let _session = crate::kernel::VerificationSession::enter();
            let p = Address::symbolic(Variable(991_010));
            let c = |n: u32| {
                if native {
                    uint64_literal(u64::from(n))
                } else {
                    int32_literal(n)
                }
            };
            let end = match (symbolic, native) {
                (true, true) => uint64_var(Variable(991_011)),
                (true, false) => int32_var(Variable(991_011)),
                (false, _) => c(8),
            };
            let less = |a, b| {
                if native {
                    root_conditions::uint64_less_than(a, b)
                } else {
                    root_conditions::signed_less_than(a, b)
                }
            };
            let range = |a, b| {
                if native {
                    uint64_range(p.clone(), a, b, 4)
                } else {
                    int32_width_range(p.clone(), a, b, 4)
                }
            };
            let facts = PureFactContext::new()
                .assume_condition_field(less(c(2), end.clone()), true)
                .assume_condition_field(less(end.clone(), c(64)), true);
            let first = ResourceFact::own_memory(range(c(0), c(2)));
            let tail = range(
                c(match case {
                    "gap" => 3,
                    "overlap" => 1,
                    _ => 2,
                }),
                end.clone(),
            );
            let second = match case {
                "view" => ResourceFact::view_memory(tail),
                "zero" => ResourceFact::Own(Resource::Memory(tail), Box::new(0u32.into())),
                "negative" => ResourceFact::Own(Resource::Memory(tail), Box::new(u32::MAX.into())),
                "provenance" => ResourceFact::own_memory(
                    tail.with_provenance(Address::symbolic(Variable(991_012))),
                ),
                _ => ResourceFact::own_memory(tail),
            };
            let context = ResourceContext::new_with_equalities(&facts)
                .unchecked_with_facts([first.clone(), second.clone()]);
            context.admit_memory_input(&facts);
            let required = ResourceFact::own_memory(range(c(0), end).with_typed_carrier());
            for _ in 0..3 {
                assert_eq!(
                    context.satisfies_fact(&required, &facts),
                    case == "owned",
                    "{native}/{case}"
                );
                assert!(context.contains_exact_representation(&first));
                assert!(context.contains_exact_representation(&second));
            }
            assert_eq!(
                context
                    .clone()
                    .without_fact_incrementally(&required, &facts)
                    .is_some(),
                // Narrow fragment transfer retains the supplied carrier;
                // unlike entailment, it need not establish the requested one.
                case == "owned" || (!symbolic && !native && case == "provenance"),
                "consumption {native}/{case}"
            );
            if case == "owned" {
                let child = context
                    .clone()
                    .without_fact_incrementally(&first, &facts)
                    .unwrap();
                assert!(!child.satisfies_fact(&required, &facts));
                assert!(context.satisfies_fact(&required, &facts));
            }
        }
    }
}

#[test]
fn prepared_footprint_tracks_branch_merges_and_live_ownership() {
    use crate::kernel::equality_graph::ADDRESS_CLASS_REGISTRATIONS;
    let parent = PureFactContext::new();
    let p = Address::symbolic(Variable(896_500));
    let q = Address::symbolic(Variable(896_501));
    let range =
        |base: &Address| int32_width_range(base.clone(), 0, int32_var(Variable(896_502)), 1);
    let held = ResourceFact::own_memory(range(&p));
    let resources = ResourceContext::new_with_equalities(&parent).unchecked_with_fact(held.clone());
    let wanted = range(&q);
    let registrations = || ADDRESS_CLASS_REGISTRATIONS.with(|count| count.get());
    let before = registrations();
    let prepared = MemoryQuery::Footprint(&wanted).register(&parent.equality_graph);
    // The start coincides with the base. Each distinct term, including
    // any selected offset parts, is registered exactly once.
    assert_eq!(registrations() - before, prepared.classes.len());
    let sibling = parent.clone();
    let child = parent
        .clone()
        .assume_condition_field(StoredConditionTerm::address_equal(&p, &q), true);
    let selects = |resources: &ResourceContext, facts: &PureFactContext| {
        let index = resources
            .current_memory_index(&facts.equality_graph)
            .unwrap();
        let before = registrations();
        let graph = &index.graph;
        let nodes = graph.term_count();
        let cursor = graph.class_cursor();
        let inputs = graph.input_key();
        let query = prepared.clone().resolve(graph);
        let class = query.footprint.unwrap();
        let entries = index.symbolic.footprint_entries(class, true);
        assert_eq!(registrations(), before);
        assert_eq!(nodes, graph.term_count());
        assert_eq!(cursor, graph.class_cursor());
        assert!(inputs == graph.input_key());
        entries.is_some_and(|ids| ids.len() == 1)
    };
    assert!(selects(&resources, &child));
    assert!(!selects(&resources, &parent));
    assert!(!selects(&resources, &sibling));
    let consumed = resources
        .fork_with_equalities(&child)
        .without_exact_representation(&held)
        .unwrap();
    assert!(!selects(&consumed, &child));
    assert!(selects(&resources, &child));
}

#[test]
fn prepared_access_selection_does_not_extend_the_graph() {
    use crate::kernel::equality_graph::ADDRESS_CLASS_REGISTRATIONS;
    let facts = PureFactContext::new();
    let base = Address::symbolic(Variable(896_000));
    let resources =
        ResourceContext::new_with_equalities(&facts).unchecked_with_fact(view(&base, 0, 8));
    resources.admit_memory_input(&facts);
    let pointer = base.with_offset(AddressOffset::raw_add(
        base.offset.clone(),
        AddressOffset::constant(4),
    ));
    let index = resources.memory_query(&facts, &pointer);
    let before = index.graph.clone();
    let registrations = ADDRESS_CLASS_REGISTRATIONS.with(|n| n.get());
    assert!(ResourceContext::indexed_access_entries(&index, &pointer, 4, false).is_some());
    let _ = ResourceContext::partial_start_entries(&index, &pointer, 4, false);
    let _ = ResourceContext::relative_access_entries(&index, &pointer, 4, false);
    assert!(
        index
            .query
            .sole_access_supplier(&index.symbolic, &pointer, false)
            .is_some()
    );
    let missing = Address::symbolic(Variable(896_001));
    assert!(ResourceContext::indexed_access_entries(&index, &missing, 4, false).is_none());
    assert_eq!(registrations, ADDRESS_CLASS_REGISTRATIONS.with(|n| n.get()));
    assert_eq!(before.term_count(), index.graph.term_count());
    assert_eq!(before.class_cursor(), index.graph.class_cursor());
    assert!(index.graph.input_key() == before.input_key());
}

#[test]
fn attached_resource_updates_advance_only_their_caller() {
    let facts = PureFactContext::new();
    let current = |r: &ResourceContext| {
        let cache = r.memory_equalities.lock().unwrap();
        std::sync::Arc::ptr_eq(&cache.published.as_ref().unwrap().resources, &r.storage)
    };
    let first = view(&Address::symbolic(Variable(896_010)), 0, 4);
    let before = facts.equality_graph.term_count();
    let resources = ResourceContext::new_with_equalities(&facts).unchecked_with_fact(first.clone());
    assert!(current(&resources));
    assert!(facts.equality_graph.term_count() > before);
    let count = facts.equality_graph.term_count();
    let second = view(&Address::symbolic(Variable(896_011)), 0, 4);
    let fork = resources.clone().unchecked_with_fact(second.clone());
    assert_eq!(facts.equality_graph.term_count(), count);
    let branch = facts.clone();
    fork.publish_memory_changes_from(&resources, &branch);
    assert!(current(&fork));
    assert!(branch.equality_graph.term_count() > count);
    assert_eq!(facts.equality_graph.term_count(), count);
    let fork = fork.without_exact_representation(&second).unwrap();
    assert!(current(&fork));
    assert!(current(&resources));
    let resources = resources.without_exact_representation(&first).unwrap();
    assert!(current(&resources));
    assert!(resources.is_empty());
}

#[test]
fn memory_index_census_excludes_query_builds_in_an_earlier_fork() {
    use crate::instrumentation::memory_index::take;
    let _session = crate::kernel::VerificationSession::enter();
    let _ = take();
    let parent = PureFactContext::new();
    let sibling = parent.clone();
    let address = Address::symbolic(Variable(896_100));
    let resources = ResourceContext::new_with_equalities(&parent).unchecked_with_facts([
        view(&address, 0, 4),
        view(&Address::symbolic(Variable(896_101)), 0, 4),
    ]);
    let initial = take();
    assert_eq!(initial.len(), 1);
    let build = &initial[&crate::instrumentation::memory_index::Site::Input];
    assert_eq!((build.calls, build.items), (1, 2));
    assert!(
        resources
            .concrete_read_entries(&address, 4, &parent)
            .unwrap()
            .exact()
    );
    assert!(take().is_empty());
    let cold = resources.memory_query(&sibling, &address);
    assert!(!cold.points_initialized);
    assert!(resources.permits_memory_read(&address, 4, &sibling));
    assert!(take().is_empty());
    assert!(
        resources
            .concrete_read_entries(&address, 4, &parent)
            .unwrap()
            .exact()
    );
    assert!(take().is_empty());
}

#[test]
fn a_checked_resource_delta_crosses_back_from_a_temporary_fork_without_its_equalities() {
    use crate::instrumentation::memory_index::take;
    let _session = crate::kernel::VerificationSession::enter();
    let address = |id: u64| Address::symbolic(Variable(896_200 + id));
    let parent = PureFactContext::new();
    let original = view(&address(0), 0, 4);
    let input = ResourceContext::new_with_equalities(&parent).unchecked_with_fact(original.clone());
    let branch = |alias| {
        parent.clone().assume_condition_field(
            StoredConditionTerm::address_equal(&address(1), &address(alias)),
            true,
        )
    };
    let actual = branch(2);
    let sibling = branch(3);
    let temporary = actual.clone().assume_condition_field(
        StoredConditionTerm::address_equal(&address(1), &address(4)),
        true,
    );
    let _ = take();
    let output = input
        .clone()
        .without_exact_representation(&original)
        .unwrap()
        .unchecked_with_fact(view(&address(1), 0, 4));
    output.publish_memory_changes_from(&input, &temporary);
    assert!(output.permits_memory_read(&address(4), 4, &temporary));
    assert!(MemoryFrames::get(&actual.equality_graph, &output.storage).is_none());
    output.publish_memory_changes_from(&input, &actual);
    assert!(
        output
            .concrete_read_entries(&address(2), 4, &actual)
            .is_some_and(|entries| entries.exact())
    );
    assert!(!output.permits_memory_read(&address(0), 4, &actual));
    assert!(!output.permits_memory_read(&address(3), 4, &actual));
    assert!(!output.permits_memory_read(&address(4), 4, &actual));
    assert!(MemoryFrames::get(&sibling.equality_graph, &output.storage).is_none());
    output.publish_memory_changes_from(&input, &sibling);
    assert!(
        output
            .concrete_read_entries(&address(3), 4, &sibling)
            .is_some_and(|entries| entries.exact())
    );
    assert!(!output.permits_memory_read(&address(2), 4, &sibling));
    assert!(input.permits_memory_read(&address(0), 4, &parent));
    assert!(!input.permits_memory_read(&address(1), 4, &parent));
    assert!(MemoryFrames::get(&parent.equality_graph, &output.storage).is_none());
    assert!(take().is_empty());
}

#[test]
fn clause_supply_and_consumption_publish_only_finished_revisions_in_their_own_fork() {
    use crate::instrumentation::memory_index::take;
    let _session = crate::kernel::VerificationSession::enter();
    let address = |i: u64| Address::symbolic(Variable(896_300 + i));
    let owner = ResourceFact::own_memory(int32_width_range(address(0), 0, 4, 1));
    let parent = PureFactContext::new();
    let input = ResourceContext::new_with_equalities(&parent)
        .unchecked_with_facts([owner.clone(), view(&address(1), 0, 4)]);
    let frame_count = |facts: &PureFactContext| {
        facts
            .equality_graph
            .with_memory_frames(|frames| frames.0.len())
    };
    assert_eq!(frame_count(&parent), 1);
    let branch = parent.clone().assume_condition_field(
        StoredConditionTerm::address_equal(&address(2), &address(3)),
        true,
    );
    let _ = take();
    let supply = input
        .fork_with_equalities(&branch)
        .unchecked_with_facts([view(&address(2), 0, 4), view(&address(4), 0, 4)]);
    assert_eq!(frame_count(&branch), 2);
    assert!(MemoryFrames::get(&branch.equality_graph, &supply.storage).is_some());
    let delayed = supply
        .clone()
        .without_fact_delaying_normalization(&owner, &branch)
        .expect("a deferred removal can be tried in isolation");
    assert!(MemoryFrames::get(&branch.equality_graph, &delayed.storage).is_none());
    delayed.publish_memory_changes_from(&supply, &branch);
    assert!(MemoryFrames::get(&branch.equality_graph, &delayed.storage).is_some());
    assert!(
        delayed
            .concrete_read_entries(&address(3), 4, &branch)
            .is_some_and(|entries| entries.exact())
    );
    let remaining = supply
        .clone()
        .without_fact_incrementally(&owner, &branch)
        .expect("the first clause consumes its owner");
    assert!(MemoryFrames::get(&branch.equality_graph, &remaining.storage).is_some());
    assert!(
        remaining
            .concrete_read_entries(&address(3), 4, &branch)
            .is_some_and(|entries| entries.exact())
    );
    assert!(!remaining.permits_memory_read(&address(0), 4, &branch));
    assert!(input.permits_memory_read(&address(0), 4, &parent));
    assert_eq!(frame_count(&parent), 1);
    assert!(take().is_empty());
}

#[test]
fn successive_fragment_reservations_keep_the_aliases_of_their_own_branch() {
    use crate::instrumentation::memory_index::take;
    let _session = crate::kernel::VerificationSession::enter();
    let at = |i: u64| Address::symbolic(Variable(896_340 + i));
    let bytes = |i, length| ResourceFact::own_memory(int32_width_range(at(i), 0, length, 1));
    let parent = PureFactContext::new();
    let input = ResourceContext::new_with_equalities(&parent).unchecked_with_facts([
        bytes(1, 1),
        bytes(2, 1),
        view(&at(3), 0, 4),
    ]);
    let first = parent
        .clone()
        .assume_condition_field(StoredConditionTerm::address_equal(&at(1), &at(0)), true);
    let both = first.clone().assume_condition_field(
        StoredConditionTerm::address_equal(&at(2), &at(0).with_offset(AddressOffset::constant(1))),
        true,
    );
    let _ = take();
    let pair = bytes(0, 2);
    // After taking the first byte, the next lookup still needs the second
    // equality. Neither the residual nor that equality belongs to the earlier branch.
    let remaining = input
        .clone()
        .without_fact_incrementally(&pair, &both)
        .expect("two separately named bytes cover one range");
    assert!(MemoryFrames::get(&both.equality_graph, &remaining.storage).is_some());
    assert!(MemoryFrames::get(&first.equality_graph, &remaining.storage).is_none());
    assert!(remaining.permits_memory_read(&at(3), 4, &both));
    assert!(!remaining.permits_memory_read(&at(0), 1, &both));
    assert!(
        input
            .clone()
            .without_fact_incrementally(&pair, &first)
            .is_none()
    );
    assert!(input.permits_memory_read(&at(1), 1, &parent));
    assert!(input.permits_memory_read(&at(2), 1, &parent));
    assert!(take().is_empty());
}
