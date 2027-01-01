//! Experimental rich kernel for systems-code proofs.
//!
//! This module keeps the LCF shape: `Theorem` is an abstract object whose
//! constructor is not public. Public theorem constructors in this module are
//! Click axioms: trusted built-in operations that produce theorem objects
//! directly.
//!
pub mod api;
pub mod program_expression;
mod region_footprint;
#[cfg(any(test, feature = "test-support"))]
// Surface tests use only part of the shared fixture library. Kernel tests
// still check every helper for dead code.
#[cfg_attr(not(test), allow(dead_code))]
pub mod test_terms;
mod types;
pub use region_footprint::RegionFootprint;
mod source_access;
pub use source_access::{
    ExecutedReferenceAccess, ExecutedReferenceBoundary, ReferenceAccessKind,
    ReferenceAccessSourceId, ReferenceBorrowSourceId,
};
pub use source_access::{StatementAssignSource, StatementStoreSource};

pub mod assumptions;
mod difference_graph;
pub mod effective_type;
mod equality_graph;
mod eval;
mod execution_value;
pub use eval::typed_reads::{
    FieldScope as TransportFieldScope, FieldSelection as TransportFieldSelection,
    record_field as record_transport_field,
};
pub use execution_value::{ExecutionValue, StoredExecutionValue, StoredMemoryValue};
pub use execution_value::{RetainedProgramValue, storage_keys::ScalarStorageKey};
pub(crate) mod fact_collections;
pub mod fact_stability;
mod fold_read_summary;
mod functions;
mod integer_exclusions;
mod literal_bytes;
pub use functions::call_supplier_selection;
mod owned_footprint_reach;
pub use owned_footprint_reach::strongly_connected_components;
mod pointer_provenance;
mod population_access;
// Population authority: checked anchor lifetimes, registrations and the C
// creation ledger.
mod population_authority;
pub(crate) use population_authority::storage_creation::CheckedPopulationAuthorityExchange;
pub(crate) use population_authority::storage_creation::CheckedPopulationMemberExchange;
pub mod quantifiers;
mod resource_description;
mod thread_confinement;
pub use functions::ResourceBodyClauseRecord;
pub use functions::check_produced_view_source;
pub use functions::containment_can_be_stated;
pub use functions::interface_join_instance_fields;
pub use functions::owned_field_holding;
#[cfg(test)]
pub(crate) use functions::rewrite_resource_instance;
pub(crate) use functions::rewrite_resource_instance_selecting_children;
pub use functions::unfold_resource_instance_naming_cells;
pub use functions::with_program_function_result;
pub use functions::{
    ContainedValueDomain, ContainedValueSlot, InstantiatedCompositeResourceFacts,
    choose_fold_witnesses, composite_body_unwritten_range, composite_extents_kept_since_opened,
    composite_resource_contained_value_domains, instance_body_memory_children,
    instantiate_composite_resource_facts_at, instantiate_composite_resource_facts_in,
    instantiate_private_member_body_facts, lower_composite_resource_condition,
    lower_composite_resource_contained, lower_composite_resource_required_facts,
    open_composite_body_initialization, open_instance_body_initialization, record_opened_witnesses,
    remember_opened_composite,
};
pub use functions::{borrowed_range_keeps_initialization, returned_range_is_initialized};
pub use functions::{
    held_objects_are_written, held_range_is_written, range_is_stated_defined, with_unwritten_range,
};
pub use resource_description::{ResourceDescription, ResourceReference};
pub use thread_confinement::propagate_body_reach;
mod iterated;
pub(crate) use iterated::apply_iterated_step;
pub(in crate::kernel) use iterated::plan_iterated_guard_store;
pub use iterated::{IteratedStep, iterated_scope_is_restored};
// V0-V6 of the stable-view migration build the checked semantic spine before
// V7 routes ordinary calls through it.
mod borrows;
#[cfg(any(test, feature = "test-support"))]
pub use borrows::BorrowLedger;

#[cfg(any(test, feature = "test-support"))]
pub use borrows::BorrowRefusal;
pub use borrows::owned_reservation_miss_for;
pub use borrows::{
    BorrowBinding, CheckedBorrowCallEvidenceSequence, CheckedBorrowTransition,
    concat_checked_borrow_evidence, empty_checked_borrow_evidence_sequence,
};
pub use borrows::{
    BorrowOriginKind, BorrowOverlapStatus, BorrowRefusalCategory, BorrowRefusalDiagnostic,
    BorrowRefusalOperation, BorrowRefusalSubject,
};
mod byte_representation_laws;
mod creation_sequence;
mod integer_truncation_laws;
mod resource_conjunction;
pub use byte_representation_laws::prove_uint32_from_le_bytes;
mod separation_laws;
pub use resource_conjunction::ResourceConjunction;
pub(crate) use separation_laws::resource_viewable;
pub use separation_laws::{
    observe_memory_view, prove_resource_law, prove_viewable_restrict, prove_viewable_star,
};
pub use separation_laws::{
    prove_separation_adjacent_ranges, prove_separation_contains_element,
    prove_separation_distinct_elements, prove_separation_elements, prove_separation_rebase,
    prove_separation_restrict, prove_separation_subrange,
};
mod loops;
pub mod machine_integer;
mod memory_history;
pub mod model_fields;
mod mutexes;
mod named_authority;
pub use integer_truncation_laws::{
    integer_truncation_law_requirements, prove_integer_truncation_law,
};
mod nat_integer;
pub(crate) use nat_integer::is_nat_integer_image;
pub use nat_integer::{check_nat_integer_law, is_conversion_nat_type};
mod object_types;
pub use object_types::{
    is_checked_call_type_fact, is_object_type_predicate_name, object_class_spelling,
    object_type_predicate_class, object_type_predicate_name, object_type_predicate_spelling,
};
mod primitives;
#[cfg(any(test, feature = "test-support"))]
pub use primitives::take_whole_normalization_facts;
pub mod proof;
mod pthread;
mod publication;
pub mod sorry;
pub use fold_read_summary::{CheckedFoldReadSummary, FoldReadDecline, FoldReadDefinition};
#[cfg(any(test, feature = "test-support"))]
pub use fold_read_summary::{
    clear_fold_read_summaries, register_fold_read_definition, registered_fold_read_summary,
};
pub use types::{MAX_VALUE_CELL_BYTES, ValueLayout, ValueLayoutScope, ValueLayouts};
pub mod reasoning;
pub use reasoning::order_reasoning::automatic_enumeration_fits;
#[cfg(any(test, feature = "test-support"))]
pub use reasoning::variable_collection::count_cells_collected;
pub mod resource_tracker;
mod spec;
pub use spec::LOOP_ITERATIONS_VARIABLE;
pub(crate) use spec::LoweredTermPath;
pub use spec::SpecCaptureRefusal;
#[cfg(any(test, feature = "test-support"))]
pub use spec::pure_slice_application_value;
pub use spec::required_constructions::is_required_construction;
pub use spec::{
    algebraic_argument_evaluation_guards, capture_spec_algebraic_value, capture_spec_integer_value,
    capture_spec_integer_value_with_guards, refine_object_pointer_argument_using_facts,
};
pub use spec::{array_ref_read_point, predicate_array_read_point};
pub use spec::{retained_sequence_equality_view, sequence_membership_view};
mod termination;
pub use termination::StatementProofInput;
pub(crate) use termination::descent_completion::DescentStep;
pub use termination::{CallDependency, program_function_call_dependencies};
pub mod thread_runtime;

// Checked internal fork/join; binding to imported pthread declarations is a
// separate checkpoint, so no C execution path invokes these rules yet.
mod threads;

pub use api::*;
pub use assumptions::arm_frame_composite_definitions;
pub use assumptions::exact_propagation::with_guarded_read_selection;
pub(crate) use assumptions::proposition_has_free_bitvector_variable;
pub(crate) use assumptions::record_implicit_consulted_premises;
pub use assumptions::{
    PureFactContextIdScope, SelectedFacts, capture_implicit_consulted_premises,
    collect_consulted_premises, finite_forall_goal_instances, with_search_attempt_rollback,
};
pub use assumptions::{current_memory_loads_in_count, current_memory_loads_in_term};
pub(crate) use equality_graph::ReadEqualityDelta;
pub use equality_graph::{ReadEqualityCheckpoint, logical_pointer_read_cell};
pub(crate) use eval::arithmetic_comparison_form;
pub use eval::canonical_condition_fact;
pub use eval::canonical_int32_offset;
pub use eval::canonical_read_at;
pub use eval::comparison_form;
#[cfg(any(test, feature = "test-support"))]
pub use eval::count_canonical_at_creation_violations;
#[cfg(any(test, feature = "test-support"))]
pub use eval::duplicate_read_names;
pub use eval::expression::recorded_local_address;
pub use eval::holds_by_read_over_write;
pub use eval::is_load_variable;
pub use eval::is_load_variable_defining_fact;
#[cfg(any(test, feature = "test-support"))]
pub use eval::is_store_fact;
#[cfg(any(test, feature = "test-support"))]
pub use eval::load_variable_fact_census;
#[cfg(any(test, feature = "test-support"))]
pub use eval::load_variable_for_cell_with_origin;
#[cfg(test)]
pub(crate) use eval::load_variable_registry_len;
#[cfg(any(test, feature = "test-support"))]
pub use eval::mixed_read_names;
pub use eval::offsets_have_same_canonical_form;
pub use eval::pointer_read_over_immediate_store;
pub use eval::proposition_mentions_load_variable;
#[cfg(any(test, feature = "test-support"))]
pub use eval::proposition_mentions_scalar_read;
pub use eval::read_over_write_execution_value;
#[cfg(any(test, feature = "test-support"))]
pub use eval::record_load_variable_defining_fact;
pub(crate) use eval::registered_load_bytes_for_variable;
pub use eval::registered_load_origin_point_for_variable;
#[cfg(test)]
pub(crate) use eval::resolve_pending_heap_allocations;
pub(crate) use eval::resolve_pending_heap_allocations_with;
#[cfg(any(test, feature = "test-support"))]
pub use eval::with_load_variable_registry_capacity;
pub use eval::written_read_operand;
pub use eval::{ScalarReadObservation, scalar_read_observation};
pub use eval::{
    UndefinedBehaviorSite, is_known_freed_at, locate_freed_pointer, locate_undefined_behavior,
    locate_undefined_behavior_in_condition,
};
pub use eval::{load_term_access_extent_at, load_term_access_width_at};
pub use eval::{registered_load_for_variable, registered_load_point_for_variable};
pub use eval::{registered_load_kind_for_variable, registered_load_read_for_variable};
pub use functions::ResourceModelArmDecision;
pub use functions::ResourceRewriteRefusal;
pub use functions::StorageWriteOutsideFootprint;
pub use functions::arm_algebraic_payload_spelling;
pub use functions::checked_composite_projection_evidence;
pub use functions::decide_resource_model_arm;
pub use functions::evaluate_guarded_contract_condition_with_loop_entry;
pub use functions::guard_contract_refusal;
pub use functions::initialize_program_function_globals;
pub use functions::initialize_program_program_storage;
pub use functions::initialize_registered_program_storage;
#[cfg(test)]
pub(crate) use functions::measure_resource_clause_attempts;
pub use functions::modified_by_value_aggregate_parameter_with_current_ensure_in_source;
pub use functions::program_type_spelling;
pub use functions::publish_instance_arms;
pub(crate) use functions::select_resource_model_arm;
pub use functions::symbolic_call_result;
pub use functions::with_static_pointer_read_cached;
pub use functions::{LoopFrameRefusal, establish_resource_derived_loop_frames};
pub use functions::{
    contract_entry_partition_facts, evaluate_function_resource_context_with_metadata,
    quantified_resource_requirement_assumptions, resource_clause_position_note,
    resource_clause_stall_note, unmatched_instance_body_views,
};
#[cfg(test)]
pub(crate) use loops::loop_state_components_match_at_back_edge;
pub use loops::memory_range_bounds_refusal;
pub use loops::{LocalsLeftFreed, LoopBinder};
pub use loops::{
    LoopConditionFeasibility, classify_loop_condition,
    loop_binder_state_components_match_at_back_edge, loop_structural_descent_failure,
};
pub(crate) use loops::{loop_binders, loop_state_with_loop_binders_rebound};
// Used through other modules' glob imports of `crate::kernel`, which the unused
// import lint does not see once nothing here is `pub`.
pub use eval::is_verified_load_variable_defining_fact;
#[allow(unused_imports)]
pub use memory_history::*;
pub use model_fields::algebraic_value_variable;
pub use primitives::ABSTRACT_VALUE_WIDTH;
pub use primitives::coalesce_written_resource_descriptions;
pub(crate) use primitives::resource_context_has_symbolic_range_read;
pub use primitives::*;
pub use reasoning::memory_resolution::with_closure_failure_memo;
pub(crate) use reasoning::memory_resolution::{ClosureFactCheck, closure_memoized_fact_check};
pub use reasoning::resolve_load_variables_from_registry;
pub use reasoning::substitute_pointer_value_in_proposition;
#[cfg(test)]
pub(crate) use reasoning::substitute_pointer_variable_in_proposition;
pub use reasoning::substitute_shared_integer_variable_in_pure_proposition;
pub use reasoning::{LoweringIntroduction, LoweringIntroductions};
pub use reasoning::{
    collect_bitvector_variables, collect_program_value_bitvector_variables,
    collect_spec_integer_bound_variables, collect_spec_integer_variables,
};
pub use termination::{
    CALLBACKS_DISPATCH, IndependentTerminationInputs, OrdinaryTerminationScope,
    ProgramContractBodies, ProgramContractFailure, ProgramContractGoal, ProgramContractProof,
    ProgramTerminationInputs, ProgramTerminationProof, ProvedProgramContracts, TerminationAtomKind,
    TerminationCause, TerminationCheck, TerminationCheckReport, TerminationDispatch,
    termination_predicate_spelling,
};
pub use termination::{
    TerminationRefusal, TerminationVerdicts, UnsuitableCallback, program_function_callees,
    program_termination_height_plan, static_storage_function_addresses,
};

mod prelude {
    pub(super) use super::api::*;
    pub(super) use super::eval::*;
    pub(super) use super::functions::*;
    pub(super) use super::loops::*;
    pub(super) use super::primitives::*;
    pub(super) use super::reasoning::*;
    pub(super) use super::spec::*;
    pub(super) use super::{
        ExecutionFactSource, ExecutionFacts, ExecutionValue, StoredExecutionValue,
        StoredMemoryValue,
    };
    pub(super) use std::collections::{BTreeMap, BTreeSet};
}

/// The kernel vocabulary exposed to proposition discovery.
///
/// The planner in `src/kernel/search/proposition_search.rs` uses this
/// deliberately enumerated vocabulary: the proposition and
/// term vocabulary, the derivation records it produces, the checked context
/// operations it advances state through, and the exact queries and frozen
/// atomic checkers it calls at its leaves. Nothing here issues authority --
/// a `PropositionDerivation` is inert until `check` validates it -- and
/// explicit proof operations do not use it to enter proposition search.
pub mod planning_api {
    /// Atomic answers depend on these scoped memory-reasoning modes as well
    /// as on the selected fact context.
    pub(crate) fn atomic_derivation_modes() -> (bool, bool) {
        (
            super::api::extended_dag_bridging_active(),
            super::api::explicit_dag_check_active(),
        )
    }

    pub(crate) use super::assumptions::proposition_reasoning::forall_loadable_range_parts;
    pub(crate) use super::assumptions::{
        algebraic_constructor_field_equalities, collect_proposition_conjuncts,
        proposition_derivation, reasoning_interrupted, solve_reasoning_interrupted,
    };
    pub(crate) use super::reasoning::order_reasoning::{
        FiniteForAllRange, collect_forall_chain, collect_or_cases, finite_forall_ranges,
        signed_i64_bitvector_constant,
    };
    pub use super::reasoning::path_facts::solve_builtin_prop;
    pub(crate) use super::reasoning::substitute_machine_constant_in_pure_proposition;
    pub(crate) use super::reasoning::try_substitute_bitvector_variable_in_proposition;

    pub(crate) use super::reasoning::variable_collection::{
        collect_atomic_connection_keys, collect_proposition_bitvector_variables,
        collect_proposition_connection_variables, collect_proposition_frame_variables,
    };
}

#[cfg(test)]
mod tests;

thread_local! {
    static VERIFICATION_SESSION_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// Counts the fresh sessions started on this thread, so state retained
    /// past a session (a reusable surface verification session's states)
    /// can tell whether a later fresh session replaced the tables it names.
    static VERIFICATION_SESSION_GENERATION: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// The generation of this thread's current kernel tables: it advances each
/// time an outermost `VerificationSession` starts fresh. SymbolicMemory states and other
/// arena ids minted under one generation are meaningless under another, so a
/// caller that keeps kernel-derived state after its session ends compares
/// this value before reusing that state.
pub fn verification_session_generation() -> u64 {
    VERIFICATION_SESSION_GENERATION.with(std::cell::Cell::get)
}

/// The state a session's tables held at one moment, captured by
/// [`VerificationSession::capture_state`] and reinstalled by
/// [`VerificationSession::restore_state`].
#[derive(Clone)]
pub struct VerificationSessionState {
    generation: u64,
    arena: primitives::MemoryArenaState,
    point_nodes: primitives::program_point::session_nodes::PointNodes,
    loads: eval::LoadRegistryState,
    blocks: primitives::BlockRegistriesState,
    conjunctions: resource_conjunction::Registry,
    required_constructions: spec::required_constructions::RequiredConstructionsState,
    opening_witnesses: u64,
    witness_floor: u64,
    mints: u64,
    value_layouts: types::ValueLayouts,
}

/// The kernel tables of the session a returned error was built in, which
/// its report reads: the path-graph nodes its facts' points name, the memory
/// arena whose derivations say which state a read is of, and the registries
/// that name loads and model fields. A report renders lazily, possibly on
/// another thread or after this thread's tables moved on, so the error keeps
/// them. Taken once per error that leaves a verification entry point, at one
/// handle per table entry; never per step.
#[derive(Clone)]
pub struct ReportSessionTables(VerificationSessionState);

impl ReportSessionTables {
    pub fn capture() -> Self {
        Self(VerificationSession::capture_state())
    }

    /// Makes these this thread's tables, whatever session they belong to,
    /// and returns the tables they replaced. Unlike
    /// [`VerificationSession::restore_state`], which a session uses on its
    /// own tables, this crosses generations: the caller reinstalls what it
    /// returns once the report is rendered.
    pub fn install(self) -> Self {
        let previous = VerificationSession::capture_state();
        VERIFICATION_SESSION_GENERATION.with(|generation| generation.set(self.0.generation));
        install_session_tables(&self.0);
        Self(previous)
    }
}

/// One verification's worth of kernel thread-local state.
///
/// The kernel keeps per-thread tables that are correct only within one
/// verification: the memory arena (state ids and their DAG derivations;
/// interning dedups by content, so a later verification's state with the
/// same content — a call havoc of a same-named callee, say — would inherit
/// the first verification's derivation and its mutable ranges), the load
/// registry (names are content-addressed, but their origins are live
/// states of the arena that minted them), and the memo tables keyed by
/// arena ids or by fact-set content. Entering a session at the outermost
/// verification boundary starts a fresh arena and empties every such table,
/// so two verifications on one thread are as independent as two threads.
/// Nested entries (a verification inside a verification) keep the session.
/// `verifications_on_one_thread_are_independent` is the regression.
pub struct VerificationSession {
    fresh: bool,
}

impl VerificationSession {
    fn is_active() -> bool {
        VERIFICATION_SESSION_DEPTH.with(|depth| depth.get() != 0)
    }

    pub fn enter() -> Self {
        let outermost = VERIFICATION_SESSION_DEPTH.with(|depth| {
            let current = depth.get();
            depth.set(current + 1);
            current == 0
        });
        if outermost {
            // Structural operand identities read no registry or proof state;
            // retain them across function epochs and state restores.
            proof::signed_arithmetic::clear_shared_operand_keys();
            KernelTerm::clear_float_arithmetic_observations();
            execution_value::storage_keys::clear_session_key_memos();
            types::clear_instances();
            proof::clear_selected_atom_cache();
            proof::equality_rewrite::clear_shared_exact_rewrite_cache();
            primitives::clear_shared_machine_variable_cache();
            Pointer::clear_session_pointers();
            reasoning::order_reasoning::clear_fold_affine_bases();
            quantifiers::reset_opening_witnesses(0);
            quantifiers::reset_witness_floor(0);
            model_fields::reset_mints(0);
            reasoning::clear_memory_lacks_variable();
            VERIFICATION_SESSION_GENERATION
                .with(|generation| generation.set(generation.get().wrapping_add(1)));

            resource_conjunction::clear();
            creation_sequence::restart();
            spec::required_constructions::clear_required_constructions();
            primitives::start_fresh_memory_arena();
            primitives::program_point::session_nodes::clear();
            eval::clear_load_variable_registry();
            model_fields::clear_model_field_registry();
            primitives::clear_block_alignment_registry();
            primitives::clear_never_address_taken_locals();
            eval::clear_load_canonicalization_caches();
            eval::pointer_tags::clear_tag_bound_cache();
            memory_history::clear_canonical_form_caches();
            reasoning::memory_resolution::clear_canonical_memory_cache();
            reasoning::memory_resolution::clear_memory_resolution_memos();
            assumptions::clear_assumption_memos();
            primitives::clear_machine_observation_memo();
            api::clear_borrowed_input_root_memo();
            reasoning::variable_collection::clear_shared_memory_variables();
            functions::clear_automatic_lifetime_retirement();
        }
        Self { fresh: outermost }
    }

    /// Joins this thread's current tables as a nested entry without
    /// clearing them, for a caller that retains state built under those
    /// tables (a reusable surface verification session) and checks it
    /// against them. Verifications inside the guard join too, instead of
    /// starting fresh tables that would invalidate the retained state.
    pub fn resume() -> Self {
        VERIFICATION_SESSION_DEPTH.with(|depth| depth.set(depth.get() + 1));
        Self { fresh: false }
    }

    /// Captures the state this thread's tables hold for the current
    /// session: the memory arena and every registry a session entry clears.
    /// Memo caches are not captured; they only remember answers.
    ///
    /// A reusable session captures this once its retained environment is
    /// built, and restores it before each check. The capture shares storage
    /// with the live tables, so it costs one handle per table entry.
    pub fn capture_state() -> VerificationSessionState {
        VerificationSessionState {
            generation: verification_session_generation(),
            arena: primitives::capture_memory_arena(),
            point_nodes: primitives::program_point::session_nodes::capture(),
            loads: eval::capture_load_variable_registry(),
            blocks: primitives::capture_block_registries(),
            conjunctions: resource_conjunction::capture(),
            required_constructions: spec::required_constructions::capture_required_constructions(),
            opening_witnesses: quantifiers::opening_witness_count(),
            witness_floor: quantifiers::witness_floor(),
            mints: model_fields::mint_count(),
            value_layouts: types::ValueLayouts::current(),
        }
    }

    /// How many entries this thread's memory arena, path-graph nodes and load
    /// registries hold, for regressions that a reusable session's checks leave
    /// nothing behind.
    #[cfg(any(test, feature = "test-support"))]
    pub fn state_entry_count() -> usize {
        primitives::memory_arena_entry_count()
            + primitives::program_point::session_nodes::len()
            + eval::load_registry_entry_count()
            + resource_conjunction::len()
    }

    /// Returns this thread's tables to a captured state and drops every memo
    /// cache, so a check starts from exactly what the capture's holder built
    /// and nothing an earlier check interned, named, or memoized remains.
    ///
    /// Without this, each check on a reusable session leaves its states'
    /// storage pinned, its load names registered, and its memo entries
    /// cached, and the tables grow with every check. Anything created after
    /// the capture is meaningless after a restore; the holder keeps only
    /// state that existed when it captured.
    ///
    /// Returns `false`, changing nothing, when the tables belong to another
    /// session generation: the capture's ids would name nothing there.
    pub fn restore_state(state: &VerificationSessionState) -> bool {
        if verification_session_generation() != state.generation {
            return false;
        }

        install_session_tables(state);
        true
    }

    /// Whether this entry started the session (and so cleared the kernel's
    /// tables), as opposed to joining an enclosing one. Callers holding
    /// their own per-verification caches of kernel states clear them on
    /// a fresh session.
    pub fn is_fresh(&self) -> bool {
        self.fresh
    }
}

/// Installs `state`'s tables on this thread and drops every memo cache, so
/// nothing interned, named, or memoized under the tables it replaces remains.
fn install_session_tables(state: &VerificationSessionState) {
    resource_conjunction::restore(&state.conjunctions);
    spec::required_constructions::restore_required_constructions(&state.required_constructions);
    primitives::restore_memory_arena(&state.arena);
    primitives::program_point::session_nodes::restore(&state.point_nodes);
    eval::restore_load_variable_registry(&state.loads);
    primitives::restore_block_registries(&state.blocks);
    quantifiers::reset_opening_witnesses(state.opening_witnesses);
    quantifiers::reset_witness_floor(state.witness_floor);
    model_fields::reset_mints(state.mints);
    state.value_layouts.clone().install();
    reasoning::clear_memory_lacks_variable();
    eval::clear_load_canonicalization_caches();
    memory_history::clear_canonical_form_caches();
    reasoning::memory_resolution::clear_canonical_memory_cache();
    reasoning::memory_resolution::clear_memory_resolution_memos();
    assumptions::clear_assumption_memos();
    primitives::clear_machine_observation_memo();
    api::clear_borrowed_input_root_memo();
    reasoning::variable_collection::clear_shared_memory_variables();
    functions::clear_automatic_lifetime_retirement();
    Pointer::clear_session_pointers();
}

/// Drops every memoized answer that may depend on which locals the session
/// considers never address-taken. Used only when that set shrinks mid-session,
/// which no caller does today; see `record_never_address_taken_locals`.
pub fn clear_memory_resolution_memos_and_caches() {
    reasoning::memory_resolution::clear_memory_resolution_memos();
    reasoning::memory_resolution::clear_canonical_memory_cache();
    assumptions::clear_assumption_memos();
}

/// Begins a new load-origin epoch for the function about to be verified;
/// see `registered_load_origin_for_variable`. Ids stay session-wide.
pub fn begin_load_origin_epoch() {
    eval::begin_load_origin_epoch();
    // Memo entries earlier functions built are charged again on their first
    // use, so a function's work is what verifying it alone costs.
    crate::instrumentation::advance_memo_generation();
    primitives::start_program_point_numbering();
}

impl Drop for VerificationSession {
    fn drop(&mut self) {
        VERIFICATION_SESSION_DEPTH.with(|depth| depth.set(depth.get() - 1));
    }
}

mod execution_facts;
#[cfg(any(test, feature = "test-support"))]
pub use execution_facts::indexed_execution_facts;
#[cfg(any(test, feature = "test-support"))]
pub use execution_facts::merged_index_facts;
pub use execution_facts::{ExecutionFactSource, ExecutionFacts, ExecutionFactsIter};

// Search has no authority to construct proof successors.
pub mod search;

pub use spec::prepare_spec_integer_argument;

pub(crate) use memory_history::resource_field_values_proven_equal;
