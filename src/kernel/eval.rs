use super::prelude::*;

pub(in crate::kernel) mod byte_position;
mod byte_view;
pub(super) mod expression;
mod retained_expression;
pub(in crate::kernel) use retained_expression::{
    evaluate_expression_value_paths, retain_read_for_signed_widening,
};
mod memory_loads;
pub(in crate::kernel) use memory_loads::{
    ComparisonMemo, copied_boolean_member, may_be_a_new_block, operand_mentions_a_memory_load,
    shared_condition_mentions_a_memory_load, tested_boolean_byte,
};
pub(in crate::kernel) mod operators;
pub(in crate::kernel) use operators::points_into_live_object;
pub(in crate::kernel) mod pointer_tags;
mod statements;
pub(in crate::kernel) mod typed_reads;
mod undefined_site;
pub(in crate::kernel) use statements::{
    ModeledAllocator, aggregate_copy_bounds_duty, current_store_owner,
    end_scope_automatic_lifetimes, missing_aggregate_copy_read_resource,
    rebase_resolved_allocation, refresh_locals_a_pointer_may_reach,
    refresh_scalar_local_after_memory_store, refresh_scalar_local_from_memory,
    retire_automatic_storage_owner, return_authority_refusal,
    uint64_allocation_size_bytes_are_exact, without_read_step_results,
};
pub use undefined_site::{
    UndefinedBehaviorSite, is_known_freed_at, locate_freed_pointer, locate_undefined_behavior,
    locate_undefined_behavior_in_condition,
};

thread_local! {
    static IN_CONDITIONAL_OPERAND: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Prefer explicit domains for written statement proofs. Legacy conditional
/// operands and specification evaluation retain their own definedness paths.
fn retains_written_statement_domains(assumptions: &PureFactContext) -> bool {
    assumptions.retains_written_statement_domains()
        && !assumptions.retains_argument_obligations()
        && !SpecificationAccessScope::is_active()
        && !IN_CONDITIONAL_OPERAND.get()
}

/// An unresolved safety check in this operand is owed under the condition
/// that selected it. The caller attaches those already evaluated conditions.
fn evaluate_conditional_operand<T>(evaluate: impl FnOnce() -> T) -> T {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            IN_CONDITIONAL_OPERAND.set(self.0);
        }
    }
    let _restore = Restore(IN_CONDITIONAL_OPERAND.replace(true));
    evaluate()
}

/// A conditional operand owes its arithmetic bounds only when it executes.
/// The caller supplies the facts just produced by evaluating the condition,
/// before executing the selected operand. Its result and later facts cannot
/// justify an earlier operation.
fn guard_conditional_arithmetic(prefix: &ExecutionFacts, obligations: &mut [ProofObligation]) {
    guard_obligations(prefix.iter(), obligations, |bound| {
        bound.float_to_integer_bound
            || bound.unsigned_divisor
            || bound.signed_arithmetic_bound
            || bound.pointer_comparison
    });
}

/// The same for the comparisons of a loop test that is evaluated one conjunct
/// at a time. `earlier` holds what the conjuncts before this one decided.
pub(in crate::kernel) fn guard_conjunct_comparisons<'a>(
    earlier: impl Iterator<Item = &'a ExecutionPureFact>,
    obligations: &mut [ProofObligation],
) {
    guard_obligations(earlier, obligations, |bound| bound.pointer_comparison);
}

fn guard_obligations<'a>(
    prefix: impl Iterator<Item = &'a ExecutionPureFact>,
    obligations: &mut [ProofObligation],
    is_guarded: impl Fn(&ProofObligation) -> bool,
) {
    if !obligations.iter().any(&is_guarded) {
        return;
    }
    let guards = prefix
        .filter_map(|fact| {
            crate::instrumentation::record_deterministic_work(1);
            let proposition = fact.proposition();
            (fact.is_public()
                && !fact.is_certified()
                && matches!(proposition, Proposition::ConditionIs(..)))
            .then_some(proposition)
        })
        .collect::<Vec<_>>();
    if guards.is_empty() {
        return;
    }
    for obligation in obligations.iter_mut().filter(|bound| is_guarded(bound)) {
        let held = obligation.held_when_compared.clone();
        *obligation = obligation.clone().map_proposition(|goal| {
            guards.iter().rev().fold(goal, |body, guard| {
                crate::instrumentation::record_deterministic_work(1);
                Proposition::Implies(Box::new((*guard).clone()), Box::new(body))
            })
        });
        // The guards are added around the goal, which is otherwise unchanged.
        obligation.held_when_compared = held;
    }
}

/// Retain each sequential volatile access as a unique, kernel-certified fact.
/// The event id is allocated from the execution's existing fresh-variable
/// stream, so repeated accesses remain distinct even when they have the same
/// address and value. This is deliberately an access trace only: it does not
/// model threads, atomicity, signals, or external device state.
///
/// The id comes through [`ExecutionBudget::allocate_kernel_variable`] like
/// every other kernel allocation. It used to be taken by incrementing the
/// counter directly, which skipped the range check: a long enough run of
/// volatile accesses walked the counter past the ceiling into the ranges the
/// surface's quantifier and binder variables reserve, silently, instead of
/// refusing.
fn volatile_access_fact(
    budget: &mut ExecutionBudget,
    kind: VolatileAccessKind,
    pointer: Address,
    value_type: ProgramType,
    value: impl Into<crate::kernel::StoredProgramValue>,
) -> ExecutionResult<ExecutionPureFact> {
    crate::instrumentation::record_deterministic_work(1);
    let id = VolatileEventId(budget.allocate_kernel_variable()?.0);
    Ok(ExecutionPureFact::certified(Proposition::VolatileAccess(
        std::sync::Arc::new(VolatileAccess {
            id,
            kind,
            pointer,
            value_type,
            value: value.into(),
        }),
    )))
}

#[cfg(test)]
pub(in crate::kernel) use byte_view::{ContainingIntegerCell, integer_cell_byte};
pub(in crate::kernel) use byte_view::{
    assemble_declared_uint32_after_byte_store, byte_view_load_value, containing_integer_cell,
    declared_uint32_read_representation, indexed_uint32_byte_read, integer_cell_with_byte,
    known_integer_byte, mask_byte,
};
pub(super) use expression::*;
pub(crate) use memory_loads::LOAD_VARIABLE_RANGE;
#[cfg(test)]
pub(in crate::kernel) use memory_loads::abstract_value_source;
#[cfg(test)]
pub(in crate::kernel) use memory_loads::canonical_cell_read;
pub(crate) use memory_loads::canonical_condition;
pub use memory_loads::canonical_condition_fact;
pub use memory_loads::canonical_int32_offset;
pub use memory_loads::canonical_read_at;
#[cfg(any(test, feature = "test-support"))]
pub(in crate::kernel) use memory_loads::canonical_read_of_load;
pub(crate) use memory_loads::canonical_root;
pub(crate) use memory_loads::canonicalized_offset_index;
pub(crate) use memory_loads::check_canonical_at_creation;
pub(in crate::kernel) use memory_loads::complete_loaded_word;
#[cfg(any(test, feature = "test-support"))]
pub use memory_loads::count_canonical_at_creation_violations;
#[cfg(any(test, feature = "test-support"))]
pub use memory_loads::duplicate_read_names;
#[cfg(test)]
pub(super) use memory_loads::evaluate_logical_memory_load_paths;
#[cfg(test)]
pub(super) use memory_loads::evaluate_memory_load_paths;
pub(in crate::kernel) use memory_loads::holds_boolean_byte;
pub use memory_loads::is_load_variable;
pub use memory_loads::is_load_variable_defining_fact;
#[cfg(any(test, feature = "test-support"))]
pub use memory_loads::is_store_fact;
pub use memory_loads::is_verified_load_variable_defining_fact;
pub(crate) use memory_loads::latest_pointer_read_observation;
#[cfg(any(test, feature = "test-support"))]
pub(crate) use memory_loads::load_registry_entry_count;
#[cfg(any(test, feature = "test-support"))]
pub use memory_loads::load_variable_fact_census;
#[cfg(test)]
pub(crate) use memory_loads::load_variable_for_cell;
#[cfg(any(test, feature = "test-support"))]
pub use memory_loads::load_variable_for_cell_with_origin;
pub(crate) use memory_loads::load_variable_for_exact_cell;
#[cfg(test)]
pub(crate) use memory_loads::load_variable_registry_len;
pub(crate) use memory_loads::loaded_pointer_predates_block;
pub(crate) use memory_loads::loaded_pointer_stored_address;
pub(in crate::kernel) use memory_loads::mint_load_variable_at;
#[cfg(any(test, feature = "test-support"))]
pub use memory_loads::mixed_read_names;
pub(in crate::kernel) use memory_loads::observed_scalar_read_width;
pub use memory_loads::offsets_have_same_canonical_form;
pub use memory_loads::proposition_mentions_load_variable;
#[cfg(any(test, feature = "test-support"))]
pub use memory_loads::proposition_mentions_scalar_read;
#[cfg(test)]
pub(in crate::kernel) use memory_loads::read_access_width;
pub use memory_loads::read_over_write_execution_value;
#[cfg(any(test, feature = "test-support"))]
pub use memory_loads::record_load_variable_defining_fact;
pub(in crate::kernel) use memory_loads::record_read_access_width;
pub(crate) use memory_loads::registered_load_bytes_for_variable;
pub use memory_loads::registered_load_for_variable;
pub use memory_loads::registered_load_kind_for_variable;
#[cfg(test)]
pub(crate) use memory_loads::registered_load_origin_for_variable;
pub use memory_loads::registered_load_read_for_variable;
pub(in crate::kernel) use memory_loads::retained_cell_holds_its_own_read;
#[cfg(any(test, feature = "test-support"))]
pub use memory_loads::with_load_variable_registry_capacity;
pub(in crate::kernel) use memory_loads::with_read_over_write_operand;
pub use memory_loads::written_read_operand;
pub(in crate::kernel) use memory_loads::zero_value;
pub(crate) use memory_loads::{
    LoadRegistryState, begin_load_origin_epoch, capture_load_variable_registry,
    clear_load_canonicalization_caches, clear_load_variable_registry,
    restore_load_variable_registry,
};
pub(in crate::kernel) use memory_loads::{
    RewrittenScalarRead, read_observation_at, scalar_read_origin_for_cell, select_exact_scalar_cell,
};
pub use memory_loads::{ScalarReadObservation, scalar_read_observation};
pub(crate) use memory_loads::{arithmetic_comparison_form, literal_form};
pub(in crate::kernel) use memory_loads::{
    cached_symbolic_storage_cell_value, canonical_written_read_at_width,
    symbolic_storage_cell_value,
};
pub(crate) use memory_loads::{canonical_cell_value, point_named_pointer_cell_read};
pub(in crate::kernel) use memory_loads::{canonical_machine_operand, same_canonical_int32};
pub(super) use memory_loads::{
    canonical_offset_term, evaluate_exact_logical_memory_load, evaluate_indexed_read,
    evaluate_logical_memory_load_paths_at, evaluate_retained_indexed_read,
    evaluate_retained_memory_load_paths, evaluate_spec_memory_load_paths, symbolic_load_value,
};
pub(in crate::kernel) use memory_loads::{canonical_selected_read_value, selected_scalar_read};
pub(in crate::kernel) use memory_loads::{canonical_stage_read, selected_float_input};
pub(in crate::kernel) use memory_loads::{
    comparison_cell_of_exact_read, indexed_comparison_read_point,
};
pub use memory_loads::{comparison_form, holds_by_read_over_write};
pub(crate) use memory_loads::{is_selected_scalar_read, registered_scalar_read_term};
pub(in crate::kernel) use memory_loads::{
    latest_scalar_read_observation, latest_wide_load_read, registered_load_origin_read_for_variable,
};
pub use memory_loads::{load_term_access_extent_at, load_term_access_width_at};
pub(crate) use memory_loads::{
    loaded_pointer_read_heap_identities, loaded_pointer_read_predates_block,
    record_pointer_load_source, typed_pointer_read_variable,
};
pub(in crate::kernel) use memory_loads::{memory_shown_cell_value, with_memory_shown_cell};
pub(in crate::kernel) use memory_loads::{name_written_load, named_scalar_read_observation};
pub(in crate::kernel) use memory_loads::{observe_entry_integer_cell, point_named_cell_read};
pub use memory_loads::{
    registered_load_origin_point_for_variable, registered_load_point_for_variable,
};
pub(super) use operators::pointer_offset_by_bytes_paths;
pub(super) use operators::*;
#[cfg(test)]
pub(super) use statements::execute_execution_statement;
pub(super) use statements::memory_write_storage_outcome;
#[cfg(test)]
pub(super) use statements::paths_after_scope_exit;
#[cfg(test)]
pub(crate) use statements::resolve_pending_heap_allocations;
pub(crate) use statements::resolve_pending_heap_allocations_with;
pub(super) use statements::{
    StatementJudgment, execute_execution_statement_paths, execute_loop_iteration_paths,
    execute_statement_paths, execute_statement_paths_with_prefix,
};
pub(super) use statements::{sync_retained_stack_local, sync_stack_local};

pub use memory_loads::pointer_read_over_immediate_store;
pub(crate) use memory_loads::{
    call_kept_object_source_point, pointer_read_over_write_program_value, stored_slice_of_load,
};
pub(in crate::kernel) use memory_loads::{
    call_kept_read_source_point, names_before_kept_calls, recent_values_possibly_read,
    recent_values_written_to,
};

#[cfg(test)]
pub(crate) use memory_loads::slice_read_over_write_value;

pub(crate) use memory_loads::loaded_pointer_stored_block;

pub(in crate::kernel) type ExecutionValuePath = ExpressionPath<ExecutionValue>;

#[cfg(test)]
mod volatile_access_tests;
