// The tracker answers about constructed histories here: each test builds the
// recorded edges directly, so a stop kind is pinned by the edge that produced
// it rather than by a proof that happens to reach it.
use super::*;
use crate::kernel::intern_memory;
use crate::kernel::{CompareRelation, MachineIntegerType};

fn block(name: &str) -> AddressBase {
    AddressBase::Concrete(name.to_string())
}

fn at(block: AddressBase, offset: i64) -> Address {
    Address::new(block, AddressOffset::constant(offset))
}

fn one() -> ProgramValue {
    ProgramValue::Int32(OldMachineTerm::constant(1))
}

fn point(memory: &SymbolicMemory) -> ProgramPoint {
    ProgramPoint::at(&intern_memory(memory.clone()))
}

fn entry_memory() -> SymbolicMemory {
    SymbolicMemory::new()
        .with_block(block("global:g"), 16)
        .with_block(block("global:h"), 16)
        .with_block(block("local:f:i"), 4)
}

/// A release edge's base is the memory the `free` started from, with the
/// constructor that made it: a trace legend explains it, and a walk across
/// the release reaches the history before it. A base interned after the
/// release dropped its live entry was a state no constructor recorded,
/// printed as an internal error in every trace through a `free`.
#[test]
fn a_release_is_based_on_the_memory_it_started_from() {
    let fresh = Address::new(AddressBase::Heap(1), AddressOffset::constant(0));
    let live = entry_memory()
        .with_heap_allocation_claim(fresh.clone(), AllocationSize::int32(16))
        .expect("a fresh allocation claim");
    let before = intern_memory(live.clone());
    let freed = intern_memory(
        live.free_heap_block(&fresh, &PureFactContext::new())
            .expect("the allocation is live, so it can be released"),
    );
    let derivation = freed.derivation().expect("a release records its edge");
    let MemoryDerivation::HeapFreed { base, .. } = derivation.as_ref() else {
        panic!("a release records a `HeapFreed` edge");
    };
    assert_eq!(base, &before, "the edge starts from the pre-free memory");
    assert!(
        base.memory().diagnostic_construction().is_some(),
        "the base keeps the constructor that produced it"
    );
}

/// Two facts that differ only in which version they read: the tracker names
/// the resource and both points, and refuses a pair that differs in anything
/// else.
#[test]
fn a_version_mismatch_names_the_resource_and_both_points() {
    let entry = entry_memory();
    let cell = at(block("global:g"), 0);
    let after = entry
        .clone()
        .store(at(AddressBase::Symbolic(Variable(80)), 0), one());
    let load = |memory: &SymbolicMemory| {
        OldMachineTerm::read_named(
            ProgramPoint::at(&(intern_memory(memory.clone()))),
            Box::new(cell.clone()),
            crate::kernel::LoadKind::Int32,
        )
    };
    let fact = |memory: &SymbolicMemory| {
        Proposition::condition_is(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [&load(memory), &OldMachineTerm::constant(5)],
            ),
            true,
        )
    };
    assert_eq!(
        version_mismatch(&fact(&after), &fact(&entry)),
        Some((
            // This unobserved word read retains the conservative pointer-word
            // width. A typed producer can record its precise scalar width.
            OwnedResource::Cell {
                pointer: cell.clone(),
                bytes: crate::kernel::AccessExtent::from(
                    crate::kernel::LoadKind::Int32.unrecorded_access_byte_width()
                ),
            },
            point(&after),
            point(&entry)
        ))
    );
    assert_eq!(version_mismatch(&fact(&entry), &fact(&entry)), None);

    let other = Proposition::condition_is(
        crate::kernel::StoredConditionTerm::from_written_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            [&OldMachineTerm::constant(5), &OldMachineTerm::constant(5)],
        ),
        true,
    );
    assert_eq!(version_mismatch(&fact(&after), &other), None);
}

/// The kinds whose versions are values in two saved states rather than points
/// on the memory history: a model field. It has no naming walk and no recorded
/// edge, so `same_at_states` is its whole interface, and every answer here is one keyed lookup per state plus one term
/// comparison.
mod saved_states {
    use super::*;

    fn schema() -> ResourceFieldSchema {
        ResourceFieldSchema::new(vec![
            (
                "rank".into(),
                ResourceFieldType::Program(ProgramType::Int32),
            ),
            ("mark".into(), ResourceFieldType::Integer),
        ])
        .unwrap()
    }

    fn instance(identity: u64, rank: u32, mark: i64) -> ResourceInstance {
        ResourceInstance::new(
            InstanceId::from_variable(Variable(identity)),
            "cell".into(),
            vec![ProgramValue::Int32(OldMachineTerm::constant(7)).into()].into(),
            schema(),
            vec![
                AlgebraicValue::Program(ProgramValue::Int32(OldMachineTerm::constant(rank))),
                AlgebraicValue::Integer(IntegerTerm::constant(num_bigint::BigInt::from(mark))),
            ]
            .into(),
        )
        .unwrap()
    }

    fn holding(identity: u64, rank: u32, mark: i64) -> ExecutionState {
        ExecutionState::new().with_resource_context(ResourceContext::new().unchecked_with_fact(
            ResourceFact::own(Resource::Instance(instance(identity, rank, mark))),
        ))
    }

    fn rank() -> TrackedResource<'static> {
        TrackedResource::ModelField {
            identity: InstanceId::from_variable(Variable(1)),
            children: &[],
            field_index: 0,
        }
    }

    fn not_held(missing_here: bool, missing_there: bool) -> Sameness {
        Sameness::Unknown {
            at: None,
            why: Stop {
                change: Change::NotHeld {
                    missing_here,
                    missing_there,
                },
                reason: StopReason::NotHeld,
            },
        }
    }

    fn replaced(by: Option<crate::kernel::model_fields::ModelMint>) -> Sameness {
        Sameness::Unknown {
            at: None,
            why: Stop {
                change: Change::ModelReplaced { by },
                reason: StopReason::DifferentVersion,
            },
        }
    }

    /// One state is one point: the handle decides, and no state contents are
    /// compared to reach it.
    #[test]
    fn one_state_is_one_point() {
        let state = holding(1, 3, 0);
        let point = StatePoint::at(&state);
        assert_eq!(same_at_states(rank(), point, point), Sameness::Same);
    }

    /// Two states that store the same value at the one field asked about hold
    /// one version of it, even though the states are different objects and the
    /// other field differs. Only the asked-about key is read.
    #[test]
    fn equal_stored_values_are_one_version() {
        let entry = holding(1, 3, 0);
        let after = holding(1, 3, 9);
        assert_eq!(
            same_at_states(rank(), StatePoint::at(&after), StatePoint::at(&entry)),
            Sameness::Same
        );
    }

    /// `unfold` consumed the instance, so the later state holds no field to
    /// read. A version that cannot be found is never reported the same: a
    /// field a contract did not promise must not become a premise.
    #[test]
    fn a_consumed_instance_is_unknown() {
        let entry = holding(1, 3, 0);
        let consumed = ExecutionState::new();
        assert_eq!(
            same_at_states(rank(), StatePoint::at(&consumed), StatePoint::at(&entry)),
            not_held(true, false),
            "a value only the first point has lost can still be named at the second"
        );
        assert_eq!(
            same_at_states(rank(), StatePoint::at(&entry), StatePoint::at(&consumed)),
            not_held(false, true)
        );
    }

    /// A field of another instance is another resource: the identity is part
    /// of the key, so an instance the state does not hold answers `NotHeld`
    /// rather than reading the one it does.
    #[test]
    fn another_identity_is_another_resource() {
        let entry = holding(1, 3, 0);
        let after = holding(1, 3, 0);
        let other = TrackedResource::ModelField {
            identity: InstanceId::from_variable(Variable(2)),
            children: &[],
            field_index: 0,
        };
        assert_eq!(
            same_at_states(other, StatePoint::at(&after), StatePoint::at(&entry)),
            not_held(true, true)
        );
    }

    /// A parent-qualified path is not resolved by this lookup, so it fails
    /// closed rather than answering about the parent's own field.
    #[test]
    fn a_child_path_fails_closed() {
        let entry = holding(1, 3, 0);
        let after = holding(1, 3, 0);
        let child = &["left".to_string()];
        let field = TrackedResource::ModelField {
            identity: InstanceId::from_variable(Variable(1)),
            children: child,
            field_index: 0,
        };
        assert_eq!(
            same_at_states(field, StatePoint::at(&after), StatePoint::at(&entry)),
            not_held(true, true)
        );
    }

    /// The explanation a refusal is built from carries the answer and no
    /// program point, and nothing of the states themselves.
    #[test]
    fn an_explanation_carries_the_answer_and_no_state() {
        let entry = holding(1, 3, 0);
        let after = holding(1, 4, 0);
        let explanation = explain_at_states(rank(), StatePoint::at(&after), StatePoint::at(&entry));
        assert_eq!(explanation.here, None);
        assert_eq!(explanation.there, None);
        assert_eq!(explanation.crossed_after, 0);
        assert_eq!(explanation.outcome, replaced(None));
        assert_eq!(explanation.resource.as_resource(), rank());
        assert_eq!(
            format!("{:?}", StatePoint::at(&entry)),
            "StatePoint(<saved state>)"
        );
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/kernel/resource_tracker/tests/saved_states.rs");
    }
}

/// A footprint is the third resource the rule answers about, and it has no
/// naming walk: its one caller knows both ends of the interval it cares about
/// and asks at every step in between. So these ask the rule directly.
mod footprints {
    use super::*;
    use crate::kernel::resource_tracker::step_effect::{
        Evidence, FootprintSeparation, Separation, StepEffect, affects,
    };

    fn bytes(base: Address, count: u32) -> MemoryRange {
        MemoryRange::new_with_element_width(
            base,
            OldMachineTerm::constant(0),
            OldMachineTerm::constant(count),
            1,
        )
    }

    /// The rule's answer for the step that produced `after`, asked about a
    /// footprint that is `Some(ranges)` when the kernel could name it.
    fn effect(after: &SymbolicMemory, ranges: Option<&[MemoryRange]>) -> StepEffect {
        let produced = intern_memory(after.clone());
        let derivation = produced
            .derivation()
            .expect("the constructed step records an edge");
        let no_facts = PureFactContext::new();
        affects(
            derivation.as_ref(),
            &produced,
            match ranges {
                Some(ranges) => TrackedResource::Ranges(ranges),
                None => TrackedResource::AnyMemory,
            },
            &Evidence {
                assumptions: &no_facts,
                cross_loop_havoc: false,
            },
        )
    }

    /// A write into another object cannot make a fact derived from this one
    /// stale, so the projection built over it stays.
    #[test]
    fn a_store_in_another_object_is_separate_from_a_stated_footprint() {
        let after = entry_memory().store(at(block("global:h"), 0), one());
        let footprint = [bytes(at(block("global:g"), 0), 4)];
        assert_eq!(
            effect(&after, Some(&footprint)),
            StepEffect::Separate(Separation::Footprint(
                FootprintSeparation::StoreOutsideRanges
            ))
        );
    }

    /// A write inside the stated bytes is not separate from them, whatever
    /// else the two spellings have in common.
    #[test]
    fn a_store_inside_a_stated_footprint_is_not_separate_from_it() {
        let after = entry_memory().store(at(block("global:g"), 0), one());
        let footprint = [bytes(at(block("global:g"), 0), 4)];
        assert!(!matches!(
            effect(&after, Some(&footprint)),
            StepEffect::Separate(_)
        ));
    }

    /// A block a write could be in, because the caller chose its address,
    /// reaches every footprint. This is coarser than the cell and block arms
    /// on purpose: a footprint's answer is spent *removing* a resource fact,
    /// and removing one more often is the safe direction.
    #[test]
    fn a_store_through_an_argument_reaches_every_stated_footprint() {
        let after = entry_memory().store(at(AddressBase::ExternalArgument, 64), one());
        let footprint = [bytes(at(block("global:g"), 0), 4)];
        assert!(!matches!(
            effect(&after, Some(&footprint)),
            StepEffect::Separate(_)
        ));
    }

    /// A pointer read from memory names whatever object was stored there, so a
    /// write through it reaches every footprint too. Its constant displacement
    /// says nothing about where it lands in another block: `q + 8` is `p + 0`
    /// when the stored `q` is `p - 8`.
    #[test]
    fn a_store_through_a_loaded_pointer_reaches_every_stated_footprint() {
        let cells = entry_memory();
        let source = intern_memory(cells.clone());
        let p = Address::loaded_value(&source, &at(block("global:cells"), 0));
        let q = Address::loaded_value(&source, &at(block("global:cells"), 8));
        let after = cells.store(q.offset_by_bytes(8), one());
        for footprint in [[bytes(p.clone(), 8)], [bytes(at(block("global:g"), 0), 4)]] {
            assert!(
                !matches!(effect(&after, Some(&footprint)), StepEffect::Separate(_)),
                "{footprint:?}"
            );
        }
    }

    /// Declaring an object writes no byte of any object that already existed,
    /// so it leaves every footprint alone — including one the kernel could not
    /// name, which nothing else is separate from.
    #[test]
    fn a_declaration_is_separate_from_every_footprint() {
        let after = entry_memory().with_block(block("local:f:j"), 4);
        let footprint = [bytes(at(block("global:g"), 0), 4)];
        let writes_nothing =
            StepEffect::Separate(Separation::Footprint(FootprintSeparation::WritesNothing));
        assert_eq!(effect(&after, Some(&footprint)), writes_nothing);
        assert_eq!(effect(&after, None), writes_nothing);
    }

    /// Nothing bounds a footprint the kernel could not name, so every step
    /// that writes a byte reaches it.
    #[test]
    fn an_unnamed_footprint_is_reached_by_every_write() {
        let after = entry_memory().store(at(block("global:h"), 0), one());
        assert!(!matches!(effect(&after, None), StepEffect::Separate(_)));
    }
}

/// A store at an index the path's facts place off a cell is crossed when the
/// cell's value is read on that path, and only there. The store dropped the
/// cached cell, so the state after it answers nothing by itself, and the
/// assumption-free naming walk stops at the store. Under `u != 0` the value
/// is the earlier `3`; under `u == 0` the store writes the cell, so it is the
/// stored `7`; with no fact about `u` there is none — never the `3`.
#[test]
fn a_cell_value_on_a_path_crosses_only_a_store_its_facts_place_elsewhere() {
    let cell = at(block("global:g"), 0);
    let index = OldMachineTerm::var(Variable(0));
    let written = Address::new(
        block("global:g"),
        AddressOffset::scaled_int32_node(index.clone(), 4),
    );
    let three = ProgramValue::Int32(OldMachineTerm::constant(3));
    let no_facts = PureFactContext::new();
    let before = entry_memory().store(cell.clone(), three.clone());
    let after = before
        .clone()
        .without_possible_aliasing_cells(&written, 4, &no_facts)
        .store(
            written.clone(),
            ProgramValue::Int32(OldMachineTerm::constant(7)),
        );
    assert_eq!(after.known_value(&cell), None, "the store dropped the cell");
    let after = intern_memory(after);
    let index_is_zero = |value| {
        PureFactContext::new().assume_proposition(Proposition::condition_is(
            StoredConditionTerm::int32_equal(index.clone(), OldMachineTerm::constant(0)),
            value,
        ))
    };
    assert_eq!(
        cell_value_on_path(&after, &cell, 4, &index_is_zero(false))
            .map(crate::kernel::ExecutionValue::into_native),
        None,
        "source discovery does not cross the cache-forgetting and store edges"
    );
    let (old, new, equality) = crate::kernel::tests::explicit_frame(
        &before,
        after.memory(),
        &cell,
        crate::kernel::ProgramType::Int32,
        &crate::kernel::tests::explicit_signed_elements(
            cell.clone(),
            crate::kernel::ProgramType::Int32,
            index.clone(),
            OldMachineTerm::constant(0),
            index_is_zero(false),
        ),
    )
    .expect("explicit separation preserves the stored value");
    let (ProgramValue::Int32(old), ProgramValue::Int32(new), ProgramValue::Int32(three)) =
        (old, new, three)
    else {
        panic!("complete int32 observations");
    };
    let source =
        Proposition::condition_is(StoredConditionTerm::int32_equal(old, three.clone()), true);
    assert!(crate::kernel::eval::holds_by_read_over_write(&source));
    let premises = [source, equality];
    let facts = crate::kernel::proof::PureFactStore::from_ordered(&premises);
    let condition = StoredConditionTerm::int32_equal(new, three);
    assert!(
        crate::kernel::proof::fact_reasoning::normalize_using_conditions(
            &Proposition::condition_is(condition.clone(), true),
            &premises,
            &facts,
        )
        .is_ok(),
        "the explicit frame preserves the stored value 3"
    );
    assert!(
        crate::kernel::proof::fact_reasoning::normalize_using_conditions(
            &Proposition::condition_is(condition, false),
            &premises,
            &facts,
        )
        .is_err(),
        "preservation cannot establish a different stored value"
    );
    assert_eq!(
        cell_value_on_path(&after, &cell, 4, &index_is_zero(true))
            .map(crate::kernel::ExecutionValue::into_native),
        Some(ProgramValue::Int32(OldMachineTerm::constant(7)))
    );
    assert_eq!(cell_value_on_path(&after, &cell, 4, &no_facts), None);
}

#[test]
fn branch_join_identity_retains_inputs_through_read_projection() {
    let cell = at(block("global:g"), 0);
    let other = at(block("global:h"), 0);
    let before = entry_memory();
    let a = before.clone().store(other.clone(), one());
    let b = before.clone().store(
        other.clone(),
        ProgramValue::Int32(OldMachineTerm::constant(2)),
    );
    let unchanged = a
        .clone()
        .with_interface_memory_havoc(
            Variable(981010),
            &std::collections::BTreeSet::<crate::kernel::AddressBase>::new(),
            &[&a, &b],
        )
        .unwrap();
    let c = a.store(
        cell.clone(),
        ProgramValue::UInt64(OldMachineTerm::uint64_constant(9)),
    );
    let d = b.store(
        cell.clone(),
        ProgramValue::UInt64(OldMachineTerm::uint64_constant(10)),
    );
    let changed = c
        .clone()
        .with_interface_memory_havoc(
            Variable(981010),
            &std::collections::BTreeSet::<crate::kernel::AddressBase>::new(),
            &[&c, &d],
        )
        .unwrap();
    assert!(unchanged.known_value(&cell).is_none());
    assert!(changed.known_value(&cell).is_none());
    assert_ne!(unchanged, changed);
    let project = |memory: &SymbolicMemory| {
        crate::kernel::reasoning::memory_resolution::canonical_memory_for_pointer_load(
            memory, &cell,
        )
    };
    assert_ne!(
        project(&unchanged),
        project(&changed),
        "a read projection must not erase the incoming histories"
    );
    assert!(
        !crate::kernel::reasoning::memory_resolution::memories_match_for_pointer_load(
            &unchanged, &changed, &cell
        )
    );
}

#[test]
fn branch_join_typed_agreement_checks_alias_premises_and_access_width() {
    let cell = at(block("global:g"), 0);
    let alias = Address::new(
        AddressBase::Symbolic(Variable(981021)),
        AddressOffset::constant(0),
    );
    let before = entry_memory();
    let left = intern_memory(before.clone().store(at(block("local:f:i"), 0), one()));
    let right = intern_memory(before.store(alias.clone(), one()));
    let bare = PureFactContext::new();
    let separated = bare.clone().assume_condition_field(
        StoredConditionTerm::address_equal(&alias, &at(cell.base.clone(), 8)),
        true,
    );
    let query = |facts: &PureFactContext, bytes| {
        cell_source::join_read_agreement(
            &left,
            &right,
            &cell,
            bytes,
            &step_effect::Evidence {
                assumptions: facts,
                cross_loop_havoc: false,
            },
        )
    };
    assert!(query(&bare, 8).is_none());
    let (a, b) = query(&separated, 8).expect("an alias eight bytes away misses the tag");
    assert!(a.checks_walk_from(&left, &cell, 8, &separated));
    assert!(b.checks_walk_from(&right, &cell, 8, &separated));
    assert!(
        !b.checks_walk_from(&right, &cell, 8, &bare),
        "the retained alias premise must be checked"
    );
    assert!(
        query(&separated, 16).is_none(),
        "the same write overlaps a wider read"
    );
}

/// Naming walks share one empty context for the session, but a context built
/// against a replaced logical-read table would miss every read registered
/// after the replacement, so it is rebuilt then.
#[test]
fn naming_walks_share_one_context_until_the_read_table_is_replaced() {
    let _session = crate::kernel::VerificationSession::enter();
    let first = naming_context();
    assert!(std::rc::Rc::ptr_eq(&first, &naming_context()));
    crate::kernel::equality_graph::clear_logical_pointer_reads();
    assert!(!std::rc::Rc::ptr_eq(&first, &naming_context()));
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/resource_tracker/tests.rs");
}

#[test]
fn transport_diagnostic_retains_the_actual_cell_walk_and_scope() {
    use crate::kernel::{
        take_transport_cell_walk_diagnostics, with_transport_cell_walk_diagnostics,
    };
    let entry = intern_memory(entry_memory());
    let pointer = at(block("global:g"), 0);
    let changed = intern_memory(entry.memory().clone().store(pointer.clone(), one()));
    let after = intern_memory(
        changed
            .memory()
            .clone()
            .store(at(block("local:f:i"), 0), one()),
    );
    let assumptions = PureFactContext::default();
    with_transport_cell_walk_diagnostics(|| {
        for _ in 0..2 {
            super::cell_source::memory_dag_cell_source_with_stop(
                &after,
                &pointer,
                4,
                &assumptions,
                true,
            )
            .unwrap();
        }
        // An inner check owns its observations, including after an unwind.
        let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            with_transport_cell_walk_diagnostics(|| {
                super::cell_source::memory_dag_cell_source_with_stop(
                    &entry,
                    &pointer,
                    4,
                    &assumptions,
                    true,
                )
                .unwrap();
                let inner = take_transport_cell_walk_diagnostics();
                assert_eq!(inner.len(), 1);
                assert_eq!(inner[0].stopped_at, entry);
                assert_eq!(
                    inner[0].reason,
                    "step not proved separate from the queried bytes"
                );
                panic!("restore outer collector");
            });
        }));
        let observations = take_transport_cell_walk_diagnostics();
        assert_eq!(
            observations.len(),
            1,
            "identical observations share one record"
        );
        let walk = &observations[0];
        assert_eq!(walk.start, after);
        assert_eq!(walk.stopped_at, changed);
        assert_eq!(walk.pointer, pointer);
        assert_eq!(walk.bytes, 4);
        assert_eq!(walk.crossed, 1);
        assert_eq!(walk.reason, "hop limit reached");
    });
    assert!(take_transport_cell_walk_diagnostics().is_empty());
}

#[test]
fn a_forgotten_observation_retains_only_its_complete_typed_value() {
    use super::cell_source::{CellWalkStop, memory_dag_cell_source_with_stop};
    use crate::kernel::{LoadKind, ProgramType};
    crate::kernel::memory_history::with_extended_dag_bridging(|| {
        let pointer = at(block("global:g"), 0);
        let source = intern_memory(entry_memory());
        let observed = source.memory().clone().materialize_cell_from_source(
            pointer.clone(),
            ProgramType::Int32,
            source.clone(),
        );
        let value = observed.known_value(&pointer).unwrap();
        let assumptions = PureFactContext::new();
        let forgotten = intern_memory(observed.without_possible_aliasing_cells(
            &pointer.offset_by_bytes(1),
            1,
            &assumptions,
        ));
        let (cell, stop) =
            memory_dag_cell_source_with_stop(&forgotten, &pointer, 4, &assumptions, true).unwrap();
        assert_eq!(stop, CellWalkStop::RetainedValue);
        assert_eq!(cell.resolved_value(&pointer, LoadKind::Int32), Some(value));
        assert!(cell.resolved_value(&pointer, LoadKind::Bits64).is_none());
        assert!(cell.checks_walk_from(&forgotten, &pointer, 4, &assumptions));
        let (wide, stop) =
            memory_dag_cell_source_with_stop(&forgotten, &pointer, 8, &assumptions, true).unwrap();
        assert_ne!(stop, CellWalkStop::RetainedValue);
        assert!(wide.resolved_value(&pointer, LoadKind::Bits64).is_none());
        let changed = intern_memory(forgotten.memory().clone().store(pointer.clone(), one()));
        let (cell, stop) =
            memory_dag_cell_source_with_stop(&changed, &pointer, 4, &assumptions, true).unwrap();
        assert_eq!(stop, CellWalkStop::Affected);
        assert_eq!(cell.resolved_value(&pointer, LoadKind::Int32), Some(one()));
        let load =
            |memory| OldMachineTerm::read_named(memory, Box::new(pointer.clone()), LoadKind::Int32);
        assert!(
            crate::kernel::explicit_atomic_equality_from_memory_derivations(
                &load(ProgramPoint::at(&source)),
                &load(ProgramPoint::at(&forgotten)),
                &assumptions,
            )
        );
        assert!(
            !crate::kernel::explicit_atomic_equality_from_memory_derivations(
                &load(ProgramPoint::at(&source)),
                &load(ProgramPoint::at(&changed)),
                &assumptions,
            )
        );
    });
}

#[test]
fn retained_boolean_dependencies_keep_read_order_and_opaque_calls() {
    use crate::kernel::{KernelTermImport, PureFunctionArgument};
    let memory = intern_memory(entry_memory());
    let read = |name| {
        OldMachineTerm::read_named(
            ProgramPoint::at(&memory),
            Box::new(at(block(name), 0)),
            LoadKind::Int32,
        )
    };
    let source = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
        MachineIntegerType::Int32,
        CompareRelation::Equal,
        [
            &OldMachineTerm::written_binary(
                MachineIntegerType::Int32,
                crate::kernel::MachineBinaryOp::Add,
                read("global:g"),
                read("global:h"),
            ),
            &OldMachineTerm::constant(0),
        ],
    );
    let application = crate::kernel::SharedPureApplication::intern(
        "opaque_dependency".into(),
        vec![PureFunctionArgument::Value(ProgramValue::Int32(read(
            "local:f:i",
        )))],
    );
    let root = crate::kernel::KernelTerm::boolean_if_raw([
        KernelTermImport::default().stored_condition(&source),
        StoredConditionTerm::from_written_call(&application).kernel_operand(),
        crate::kernel::KernelTerm::boolean_literal(false),
    ]);
    let mut native = Vec::new();
    collect_condition_operand_reads(source.producer_view(), &mut native);
    let fact =
        Proposition::condition_is(StoredConditionTerm::from_root(root.clone()).unwrap(), true);
    let shared = reads_of_proposition(&fact);
    let mut expected = Vec::new();
    for name in ["global:g", "global:h"] {
        collect_bitvector_reads(&read(name), &mut expected);
    }
    assert_eq!(expected.len(), 2);
    assert_eq!(native, expected);
    assert_eq!(shared, expected);
}

#[test]
fn shared_offset_condition_resource_reads_keep_native_right_first_order() {
    use crate::kernel::{BooleanOperandView, KernelTermImport};
    let memory = intern_memory(entry_memory());
    let offset = |name| {
        AddressOffset::scaled_int32_node(
            OldMachineTerm::read_named(
                ProgramPoint::at(&memory),
                Box::new(at(block(name), 0)),
                LoadKind::Int32,
            ),
            4,
        )
    };
    let source = StoredConditionTerm::written_offset_equal(
        &AddressOffset::raw_add(offset("global:g"), offset("global:h")),
        &offset("local:f:i"),
    );
    let root = KernelTermImport::default().stored_condition(&source);
    let mut expected = Vec::new();
    let mut actual = Vec::new();
    collect_condition_operand_reads(source.operand_view(), &mut expected);
    collect_condition_operand_reads(BooleanOperandView::Shared(&root), &mut actual);
    assert_eq!(expected.len(), 3);
    let Some([left, right]) = source.operand_view().written_offset_operands() else {
        unreachable!()
    };
    let mut ordered = Vec::new();
    collect_offset_reads(left, &mut ordered);
    collect_offset_reads(right, &mut ordered);
    assert_eq!(expected, ordered);
    assert_eq!(actual, expected);
}

#[test]
fn raw_pointer_condition_reads_keep_block_and_displacement_order() {
    use crate::kernel::{BooleanOperandView, KernelTermImport};
    let memory = intern_memory(entry_memory());
    let offset = |name| {
        AddressOffset::scaled_int32_node(
            OldMachineTerm::read_named(
                ProgramPoint::at(&memory),
                Box::new(at(block(name), 0)),
                LoadKind::Int32,
            ),
            4,
        )
    };
    let mut left = Address::loaded_value(&memory, &at(block("local:f:pointer_left"), 0));
    left.set_offset(AddressOffset::raw_add(
        offset("global:g"),
        offset("global:h"),
    ));
    let mut right = Address::loaded_value(&memory, &at(block("local:f:pointer_right"), 0));
    right.set_offset(offset("local:f:i"));
    let source = StoredConditionTerm::written_address_equal(&left, &right);
    let root = KernelTermImport::default().stored_condition(&source);
    let mut expected = Vec::new();
    let mut actual = Vec::new();
    collect_condition_operand_reads(source.operand_view(), &mut expected);
    collect_condition_operand_reads(BooleanOperandView::Shared(&root), &mut actual);
    assert_eq!(expected.len(), 5);
    let Some([left, right]) = source.operand_view().written_address_operands() else {
        unreachable!()
    };
    let mut ordered = Vec::new();
    collect_pointer_reads(left, &mut ordered);
    collect_pointer_reads(right, &mut ordered);
    assert_eq!(expected, ordered);
    assert_eq!(actual, expected);
}

#[test]
fn complete_pointer_conditions_keep_read_order() {
    use crate::kernel::{BooleanOperandView, KernelTermImport};
    let memory = intern_memory(entry_memory());
    let offset = |name| {
        AddressOffset::scaled_int32_node(
            OldMachineTerm::read_named(
                ProgramPoint::at(&memory),
                Box::new(at(block(name), 0)),
                LoadKind::Int32,
            ),
            4,
        )
    };
    let mut left = Address::loaded_value(&memory, &at(block("local:f:pointer_left"), 0));
    left.set_offset(AddressOffset::raw_add(
        offset("global:g"),
        offset("global:h"),
    ));
    let mut right = Address::loaded_value(&memory, &at(block("local:f:pointer_right"), 0));
    right.set_offset(offset("local:f:i"));
    let source = StoredConditionTerm::written_pointer_equal(
        &Pointer::new(left, ProgramType::Int32Pointer).with_element_count(
            OldMachineTerm::read_named(
                ProgramPoint::at(&memory),
                Box::new(at(block("local:f:count"), 0)),
                LoadKind::Bits64,
            ),
        ),
        &Pointer::new(right, ProgramType::Int32Pointer),
    );
    let root = KernelTermImport::default().stored_condition(&source);
    let mut expected = Vec::new();
    let mut actual = Vec::new();
    collect_condition_operand_reads(source.operand_view(), &mut expected);
    collect_condition_operand_reads(BooleanOperandView::Shared(&root), &mut actual);
    assert_eq!(expected.len(), 6);
    let Some([left, right]) = source.operand_view().written_pointer_values() else {
        unreachable!()
    };
    let mut ordered = Vec::new();
    for pointer in left.pointers().chain(right.pointers()) {
        collect_pointer_reads(pointer, &mut ordered);
    }
    for count in left.metadata_operands().chain(right.metadata_operands()) {
        collect_operand_reads(count, &mut ordered);
    }
    assert_eq!(expected, ordered);
    assert_eq!(actual, expected);
}

#[test]
fn boolean_reads_report_only_the_one_byte_cell() {
    let memory = intern_memory(entry_memory());
    let pointer = Address::new(
        AddressBase::Symbolic(Variable(999350)),
        AddressOffset::scaled_int32_node(
            OldMachineTerm::read_named(
                ProgramPoint::at(&memory),
                Box::new(at(block("global:g"), 0)),
                LoadKind::Int32,
            ),
            4,
        ),
    );
    crate::kernel::eval::record_load_access_width(memory.memory(), &pointer, 1);
    let source = crate::kernel::StoredConditionTerm::boolean_cell_read(
        crate::kernel::ProgramPoint::at(&memory),
        pointer.clone(),
    );
    let mut reads = Vec::new();
    collect_condition_operand_reads(source.operand_view(), &mut reads);
    assert_eq!(
        reads[0].resource,
        OwnedResource::Cell {
            pointer,
            bytes: 1.into()
        }
    );
    assert_eq!(reads.len(), 1);
}

/// A state at `block`'s cell 0 holding each value of `values` in turn, one
/// recorded store per step; the state after each store.
fn path_of_stores(start: &ExecutionState, stores: &[(&str, u32)]) -> Vec<ExecutionState> {
    let mut state = start.clone();
    let mut states = Vec::new();
    for (name, value) in stores {
        let memory = state.memory().clone().store(
            at(block(name), 0),
            ProgramValue::Int32(OldMachineTerm::constant(*value)),
        );
        state = state.with_memory(memory);
        states.push(state.clone());
    }
    states
}

fn start_with(names: &[&str]) -> ExecutionState {
    let memory = names.iter().fold(SymbolicMemory::new(), |memory, name| {
        memory.with_block(block(name), 4)
    });
    ExecutionState::default().with_memory(memory)
}

fn version_on_path(state: &ExecutionState, name: &str) -> Option<ProgramPointId> {
    cell_version_on_path(
        state.path_link(),
        &at(block(name), 0),
        crate::kernel::AccessExtent::from(4),
    )
    .and_then(|point| point.id())
}

/// The walk crosses steps that write other objects and stops at the store to
/// the cell.
#[test]
fn a_path_version_is_the_point_after_the_last_store_to_the_cell() {
    let start = start_with(&["slot", "other"]);
    let states = path_of_stores(&start, &[("slot", 1), ("other", 2), ("other", 3)]);
    assert_eq!(
        version_on_path(&states[2], "slot"),
        states[0].program_point().id()
    );
    assert_eq!(
        version_on_path(&states[2], "other"),
        states[2].program_point().id()
    );
}

/// Two paths that end in one interned memory are each named on their own
/// path, where the arena keeps only the first path's history.
#[test]
fn two_paths_to_equal_memory_name_a_cell_on_their_own_paths() {
    let start = start_with(&["slot", "other"]);
    let left = path_of_stores(&start, &[("slot", 1), ("other", 9)]);
    let right = path_of_stores(&start, &[("slot", 1), ("other", 9)]);
    assert_eq!(left[1].program_point(), right[1].program_point());
    assert_eq!(
        version_on_path(&left[1], "slot"),
        left[0].program_point().id()
    );
    assert_eq!(
        version_on_path(&right[1], "slot"),
        right[0].program_point().id()
    );
}

/// A join is crossed back to its split when neither arm writes the cell, and
/// is the version point when one does.
#[test]
fn a_join_is_crossed_only_when_both_arms_leave_the_cell() {
    let start = path_of_stores(&start_with(&["slot", "other"]), &[("slot", 1)]);
    let split = &start[0];
    let left = path_of_stores(split, &[("other", 2)]);
    let right = path_of_stores(split, &[("other", 3)]);
    let mut joined = left[0].clone();
    joined.join_program_points(&left[0], &right[0], split.path_link());
    assert_eq!(version_on_path(&joined, "slot"), split.program_point().id());

    let writes = path_of_stores(split, &[("slot", 4)]);
    let mut joined = left[0].clone();
    joined.join_program_points(&left[0], &writes[0], split.path_link());
    assert_eq!(
        version_on_path(&joined, "slot"),
        joined.program_point().id()
    );
}

#[test]
fn contract_offset_reads_keep_order_and_distinct_versions() {
    let _session = crate::kernel::VerificationSession::enter();
    let entry = entry_memory();
    let pointer = at(block("global:g"), 0);
    let before = point(&entry);
    let after = point(&entry.store(pointer.clone(), one()));
    for point in [&before, &after] {
        crate::kernel::eval::record_load_access_width(point.memory(), &pointer, 4);
    }
    let scaled = |point| {
        AddressOffset::scaled_int32_node(
            OldMachineTerm::read_named(point, Box::new(pointer.clone()), LoadKind::Int32),
            4,
        )
    };
    let first = scaled(before.clone());
    let second = scaled(after.clone());
    let offset = AddressOffset::raw_add(first.clone(), AddressOffset::raw_add(first, second));
    let stored = crate::kernel::StoredPointerOffset::from(offset);
    let mut reads = Vec::new();
    collect_term_reads(&Term::PointerOffset(stored), &mut reads);
    let cell = OwnedResource::Cell {
        pointer,
        bytes: 4.into(),
    };
    assert_eq!(
        reads,
        [
            ResourceRead {
                resource: cell.clone(),
                point: after
            },
            ResourceRead {
                resource: cell,
                point: before
            },
        ],
    );
}
