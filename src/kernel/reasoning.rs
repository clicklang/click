use super::prelude::*;

pub(crate) mod order_reasoning;
pub(crate) mod path_facts;
mod substitution;
#[cfg(test)]
pub(in crate::kernel) use substitution::IntegerPureSubstitutionError;
pub(in crate::kernel) use substitution::clear_memory_lacks_variable;
pub(in crate::kernel) use substitution::instantiate_integer_range_fold_step;
pub(crate) use substitution::resolve_load_variables_from_registry;
#[cfg(test)]
pub(in crate::kernel) use substitution::substitute_bitvector_variable_in_memory;
pub(in crate::kernel) mod memory_resolution;
pub(in crate::kernel) mod store_gap;
pub(in crate::kernel) mod variable_collection;
pub(super) use memory_resolution::*;
pub(super) use order_reasoning::*;
#[cfg(test)]
pub(super) use path_facts::add_address_offset_equality_execution_pure_facts;
#[cfg(test)]
pub(super) use path_facts::forall_int32;
pub(super) use path_facts::{ExactElementDelta, exact_element_delta_from_offset};
pub use path_facts::{LoweringIntroduction, LoweringIntroductions};
pub(super) use path_facts::{
    PreparedExecutionPath, add_address_equality_case_execution_pure_facts, add_condition_path_fact,
    add_internal_condition_path_fact, add_path_fact, add_proof_obligation,
    add_proof_obligation_with_context, add_required_proof_obligation_with_context,
    add_required_proof_obligation_without_search, append_required_proof_obligations,
    append_required_proof_obligations_under_path_context,
    append_required_proof_obligations_without_search, assumptions_with_path_context,
<<<<<<< HEAD
    assumptions_with_propositions, byte_offset_from_pointer_offset,
    common_pointer_offset_element_width, decide_stored_with_facts, decide_with_facts,
    disprove_builtin_prop, element_count_from_byte_operand, element_count_from_bytes,
    element_index_from_offset, memory_effect_execution_facts, memory_range_still_available,
=======
    assumptions_with_propositions, common_pointer_offset_element_width, decide_stored_with_facts,
    decide_with_facts, disprove_builtin_prop, element_count_from_byte_operand,
    memory_effect_execution_facts, memory_range_still_available,
>>>>>>> f44f70ff (Remove path-fact written-word index bridges)
    merge_execution_pure_facts_and_obligations, merge_execution_pure_facts_and_obligations_under,
    merge_facts, merge_obligations, merge_prepared_execution_path, public_execution_pure_facts,
    required_obligation_is_exactly_discharged, scaled_element_offset,
    shared_byte_offset_from_pointer_offset, shared_element_index_from_offset,
    shared_element_index_from_offset_with_facts, shared_pointer_byte_offset_from_base,
    single_scaled_index_equal_to_constant, solve_builtin_prop, uint64_size_in_elements,
    wide_index_bound_conditions, wrap_path_context, wrap_path_context_with_introductions,
    wrap_proof_facts,
};
pub(crate) use substitution::*;
pub(crate) use variable_collection::resource_context_has_read;
pub(crate) use variable_collection::*;
