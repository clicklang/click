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
    crate::kernel::test_terms::int32_literal_value(1)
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
        crate::kernel::test_terms::int32_read(
            ProgramPoint::at(&(intern_memory(memory.clone()))),
            cell.clone(),
        )
    };
    let fact = |memory: &SymbolicMemory| {
        Proposition::condition_is(
            crate::kernel::test_terms::root_condition::int32_equal(
                load(memory),
                crate::kernel::test_terms::int32_literal(5),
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
        crate::kernel::StoredConditionTerm::written_machine_comparison_with_raw_reads(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            [
                crate::kernel::test_terms::view(&crate::kernel::test_terms::int32_literal(5)),
                crate::kernel::test_terms::view(&crate::kernel::test_terms::int32_literal(5)),
            ],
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
            vec![crate::kernel::test_terms::int32_literal_value(7).into()].into(),
            schema(),
            vec![
                AlgebraicValue::Program(crate::kernel::test_terms::int32_literal_value(rank)),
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
        MemoryRange::from_bound_operands(
            base,
            crate::kernel::test_terms::stored(crate::kernel::test_terms::int32_literal(0)),
            crate::kernel::test_terms::stored(crate::kernel::test_terms::int32_literal(count)),
            1,
            crate::kernel::RangeIndexKind::Int32,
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

#[test]
fn branch_join_identity_retains_inputs_through_read_projection() {
    let cell = at(block("global:g"), 0);
    let other = at(block("global:h"), 0);
    let before = entry_memory();
    let a = before.clone().store(other.clone(), one());
    let b = before.clone().store(
        other.clone(),
        crate::kernel::test_terms::int32_literal_value(2),
    );
    let unchanged = a
        .clone()
        .with_interface_memory_havoc(
            Variable(981010),
            &std::collections::BTreeSet::<crate::kernel::AddressBase>::new(),
            &[&a, &b],
        )
        .unwrap();
    let c = a.store(cell.clone(), ProgramValue::uint64_literal(9));
    let d = b.store(cell.clone(), ProgramValue::uint64_literal(10));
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
    assert!(
        query(&separated, 8).is_some(),
        "an alias eight bytes away misses the tag"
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
fn a_store_after_a_forgotten_observation_refuses_load_equality() {
    use crate::kernel::ProgramType;
    crate::kernel::memory_history::with_extended_dag_bridging(|| {
        let pointer = at(block("global:g"), 0);
        let source = intern_memory(entry_memory());
        let observed = source.memory().clone().materialize_cell_from_source(
            pointer.clone(),
            ProgramType::Int32,
            source.clone(),
        );
        let assumptions = PureFactContext::new();
        let forgotten = intern_memory(observed.without_possible_aliasing_cells(
            &pointer.offset_by_bytes(1),
            1,
            &assumptions,
        ));
        let changed = intern_memory(forgotten.memory().clone().store(pointer.clone(), one()));
        let load = |memory| crate::kernel::test_terms::int32_read(memory, pointer.clone());
        assert!(
            !crate::kernel::memory_history::explicit_atomic_equality_from_memory_derivations_views(
                crate::kernel::test_terms::view(&load(ProgramPoint::at(&source))),
                crate::kernel::test_terms::view(&load(ProgramPoint::at(&changed))),
                &assumptions,
            )
        );
    });
}

/// [`word_cell_read`] of a scalar, which records how the cell is decoded.
fn word_scalar_read(name: &str, point: &ProgramPoint, kind: LoadKind) -> ResourceRead {
    ResourceRead {
        kind: Some(kind),
        ..word_cell_read(name, point)
    }
}

/// The read of the eight-byte cell at offset 0 of `name`, named at `point`.
/// A read whose producer recorded no width keeps the conservative
/// pointer-word width, eight bytes.
fn word_cell_read(name: &str, point: &ProgramPoint) -> ResourceRead {
    ResourceRead {
        resource: OwnedResource::Cell {
            pointer: at(block(name), 0),
            bytes: 8.into(),
        },
        point: point.clone(),
        kind: None,
    }
}

/// The `int32` read of offset 0 of `name` in `memory`.
fn int32_cell(memory: &crate::kernel::SharedMemory, name: &str) -> crate::kernel::KernelTerm {
    crate::kernel::test_terms::read_root(
        MachineIntegerType::Int32,
        ProgramPoint::at(memory),
        at(block(name), 0),
        LoadKind::Int32,
    )
}

/// `4 * <int32 at offset 0 of name>` as an unfolded offset node.
fn scaled_int32_cell(memory: &crate::kernel::SharedMemory, name: &str) -> AddressOffset {
    crate::kernel::test_terms::scaled_int32_node(int32_cell(memory, name), 4)
}

#[test]
fn stored_scalar_dependencies_visit_the_selected_cells_in_order_without_export() {
    use crate::kernel::{ExecutionValue, KernelTermExport, StoredIntegerTerm, test_terms as t};

    let _session = crate::kernel::VerificationSession::enter();
    let memory = intern_memory(entry_memory());
    let point = ProgramPoint::at(&memory);
    let first = int32_cell(&memory, "global:g");
    let second = int32_cell(&memory, "global:h");
    let root = t::int32_sum(t::int32_sum(first.clone(), second), first);
    let program = Term::ProgramValue(ExecutionValue::Shared(root.clone()).into());
    let integer =
        SharedIntegerTerm::from(t::integer_observation(MachineIntegerType::Int32, root).unwrap());
    let observed = Term::Integer(StoredIntegerTerm::from_root(integer.root().clone()).unwrap());
    let expected = [
        word_scalar_read("global:g", &point, LoadKind::Int32),
        word_scalar_read("global:h", &point, LoadKind::Int32),
    ];
    for term in [program, observed] {
        let machine_exports = KernelTermExport::machine_export_count();
        let integer_exports = KernelTermExport::integer_export_count();
        let mut reads = Vec::new();
        collect_term_reads(&term, &mut reads);
        assert_eq!(reads, expected);
        assert_eq!(KernelTermExport::machine_export_count(), machine_exports);
        assert_eq!(KernelTermExport::integer_export_count(), integer_exports);
    }
}

#[test]
fn retained_boolean_dependencies_keep_read_order_and_opaque_calls() {
    use crate::kernel::PureFunctionArgument;
    use crate::kernel::test_terms::{binary_root, int32_literal, int32_read_value, root_condition};
    let memory = intern_memory(entry_memory());
    let source = root_condition::int32_equal(
        binary_root!(
            Int32,
            Add,
            int32_cell(&memory, "global:g"),
            int32_cell(&memory, "global:h")
        ),
        int32_literal(0),
    );
    let application = crate::kernel::SharedPureApplication::intern(
        "opaque_dependency".into(),
        vec![PureFunctionArgument::from(int32_read_value(
            ProgramPoint::at(&memory),
            at(block("local:f:i"), 0),
        ))],
    );
    let root = crate::kernel::KernelTerm::boolean_if_raw([
        source.kernel_operand(),
        StoredConditionTerm::from_written_call(&application).kernel_operand(),
        crate::kernel::KernelTerm::boolean_literal(false),
    ]);
    let mut native = Vec::new();
    collect_condition_operand_reads(source.producer_view(), &mut native);
    let fact =
        Proposition::condition_is(StoredConditionTerm::from_root(root.clone()).unwrap(), true);
    let shared = reads_of_proposition(&fact);
    // Left to right through the sum; the opaque call's `local:f:i` is not a
    // read of the condition.
    let at_entry = ProgramPoint::at(&memory);
    let expected = [
        word_scalar_read("global:g", &at_entry, LoadKind::Int32),
        word_scalar_read("global:h", &at_entry, LoadKind::Int32),
    ];
    assert_eq!(native, expected);
    assert_eq!(shared, expected);
}

#[test]
fn shared_offset_condition_resource_reads_keep_native_right_first_order() {
    use crate::kernel::BooleanOperandView;
    let memory = intern_memory(entry_memory());
    let offset = |name| scaled_int32_cell(&memory, name);
    let source = StoredConditionTerm::written_offset_equal(
        &AddressOffset::raw_add(offset("global:g"), offset("global:h")),
        &offset("local:f:i"),
    );
    let root = source.kernel_operand();
    let mut actual = Vec::new();
    collect_condition_operand_reads(BooleanOperandView::Shared(&root), &mut actual);
    // The sum's right operand first, then its left, then the right side.
    let at_entry = ProgramPoint::at(&memory);
    assert_eq!(
        actual,
        [
            word_scalar_read("global:h", &at_entry, LoadKind::Int32),
            word_scalar_read("global:g", &at_entry, LoadKind::Int32),
            word_scalar_read("local:f:i", &at_entry, LoadKind::Int32),
        ]
    );
}

#[test]
fn raw_pointer_condition_reads_keep_block_and_displacement_order() {
    use crate::kernel::BooleanOperandView;
    let memory = intern_memory(entry_memory());
    let offset = |name| scaled_int32_cell(&memory, name);
    let mut left = Address::loaded_value(&memory, &at(block("local:f:pointer_left"), 0));
    left.set_offset(AddressOffset::raw_add(
        offset("global:g"),
        offset("global:h"),
    ));
    let mut right = Address::loaded_value(&memory, &at(block("local:f:pointer_right"), 0));
    right.set_offset(offset("local:f:i"));
    let source = StoredConditionTerm::written_address_equal(&left, &right);
    let root = source.kernel_operand();
    let mut actual = Vec::new();
    collect_condition_operand_reads(BooleanOperandView::Shared(&root), &mut actual);
    // Each side's block read, then its displacement's reads right first.
    let at_entry = ProgramPoint::at(&memory);
    assert_eq!(
        actual,
        [
            word_cell_read("local:f:pointer_left", &at_entry),
            word_scalar_read("global:h", &at_entry, LoadKind::Int32),
            word_scalar_read("global:g", &at_entry, LoadKind::Int32),
            word_cell_read("local:f:pointer_right", &at_entry),
            word_scalar_read("local:f:i", &at_entry, LoadKind::Int32),
        ]
    );
}

#[test]
fn complete_pointer_conditions_keep_read_order() {
    use crate::kernel::BooleanOperandView;
    use crate::kernel::test_terms::{read_root, retained_uint64};
    let memory = intern_memory(entry_memory());
    let offset = |name| scaled_int32_cell(&memory, name);
    let mut left = Address::loaded_value(&memory, &at(block("local:f:pointer_left"), 0));
    left.set_offset(AddressOffset::raw_add(
        offset("global:g"),
        offset("global:h"),
    ));
    let mut right = Address::loaded_value(&memory, &at(block("local:f:pointer_right"), 0));
    right.set_offset(offset("local:f:i"));
    let count = read_root(
        MachineIntegerType::UInt64,
        ProgramPoint::at(&memory),
        at(block("local:f:count"), 0),
        LoadKind::Bits64,
    );
    let source = StoredConditionTerm::written_pointer_equal(
        &Pointer::new(left, ProgramType::Int32.ptr())
            .with_retained_element_count(retained_uint64(count)),
        &Pointer::new(right, ProgramType::Int32.ptr()),
    );
    let root = source.kernel_operand();
    let mut actual = Vec::new();
    collect_condition_operand_reads(BooleanOperandView::Shared(&root), &mut actual);
    // Both thin pointers in address order, then the element count.
    let at_entry = ProgramPoint::at(&memory);
    assert_eq!(
        actual,
        [
            word_cell_read("local:f:pointer_left", &at_entry),
            word_scalar_read("global:h", &at_entry, LoadKind::Int32),
            word_scalar_read("global:g", &at_entry, LoadKind::Int32),
            word_cell_read("local:f:pointer_right", &at_entry),
            word_scalar_read("local:f:i", &at_entry, LoadKind::Int32),
            word_scalar_read("local:f:count", &at_entry, LoadKind::Bits64),
        ]
    );
}

#[test]
fn float_predicate_reads_keep_their_order_and_width_without_word_outputs() {
    use crate::kernel::{BooleanOperandView, KernelFloatType, KernelTerm, KernelTermExport};
    let _session = crate::kernel::VerificationSession::enter();
    let memory = intern_memory(entry_memory());
    for (format, bytes) in [(KernelFloatType::Float32, 4), (KernelFloatType::Float64, 8)] {
        let point = ProgramPoint::at(&memory);
        let pointers = ["global:h", "global:g"].map(|name| at(block(name), 0));
        let operands = pointers
            .each_ref()
            .map(|pointer| KernelTerm::float_read(format, point.clone(), pointer.shared().clone()));
        let condition = KernelTerm::float_identity(format, operands.clone()).unwrap();
        let exports = KernelTermExport::machine_export_count();
        let mut reads = Vec::new();
        collect_condition_operand_reads(BooleanOperandView::Shared(&condition), &mut reads);
        assert_eq!(reads.len(), 2);
        for ((pointer, root), read) in pointers.into_iter().zip(&operands).zip(reads) {
            assert_eq!(
                read.resource,
                OwnedResource::Cell {
                    pointer,
                    bytes: bytes.into()
                }
            );
            assert_eq!(read.point.seen_memory(), point.seen_memory());
            assert!(!root.has_exported_machine_leaf());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn boolean_reads_report_only_the_one_byte_cell() {
    let memory = intern_memory(entry_memory());
    let pointer = Address::new(
        AddressBase::Symbolic(Variable(999350)),
        crate::kernel::test_terms::scaled_int32_node(
            crate::kernel::test_terms::int32_read(
                ProgramPoint::at(&memory),
                at(block("global:g"), 0),
            ),
            4,
        ),
    );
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
            crate::kernel::test_terms::int32_literal_value(*value),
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

/// Setting a state's memory to the memory it already stands at writes
/// nothing, so the state keeps its point and a later read is named where the
/// last write left it. A store still reaches a new point.
#[test]
fn setting_unchanged_memory_keeps_the_point() {
    let start = start_with(&["slot"]);
    let stored = path_of_stores(&start, &[("slot", 1)]);
    let mut unchanged = stored[0].clone();
    unchanged.set_memory(unchanged.memory().clone());
    assert_eq!(
        unchanged.program_point().id(),
        stored[0].program_point().id()
    );
    let rewritten = path_of_stores(&unchanged, &[("slot", 2)]);
    assert_ne!(
        rewritten[0].program_point().id(),
        stored[0].program_point().id()
    );
}

/// Two paths that end in one interned memory are each named on their own
/// path, where the arena keeps only the first path's history.
#[test]
fn two_paths_to_equal_memory_name_a_cell_on_their_own_paths() {
    let start = start_with(&["slot", "other"]);
    let left = path_of_stores(&start, &[("slot", 1), ("other", 9)]);
    let right = path_of_stores(&start, &[("slot", 1), ("other", 9)]);
    assert_eq!(
        left[1].program_point().seen_memory(),
        right[1].program_point().seen_memory()
    );
    assert_ne!(left[1].program_point(), right[1].program_point());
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
    // Each read's producer records its four-byte width.
    for read_point in [&before, &after] {
        crate::kernel::eval::record_read_access_width(read_point, &pointer, LoadKind::Int32, 4);
    }
    let scaled = |point| {
        crate::kernel::test_terms::scaled_int32_node(
            crate::kernel::test_terms::int32_read(point, pointer.clone()),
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
                point: after,
                kind: Some(LoadKind::Int32),
            },
            ResourceRead {
                resource: cell,
                point: before,
                kind: Some(LoadKind::Int32),
            },
        ],
    );
}
