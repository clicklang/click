use super::*;
use crate::surface::diagnostics::*;
use crate::surface::proof::{
    instantiate_composite_resource_body_resources, pure_theorem_array_refs,
    pure_theorem_parameter_values,
};

mod algebraic_types;
mod constructor_inference;
mod declaration_expansion;
mod declaration_table;
mod definition_validation;
mod expression_analysis;
mod function_memory;
mod state_sharing;
mod type_validation;
use algebraic_types::*;
pub(in crate::surface) use algebraic_types::{
    instantiate_field_type, resource_match_arm_scopes, resource_unmatched_body_scope,
    validate_query,
};
pub(in crate::surface) use constructor_inference::unapplied_constructor_message;
pub(super) use declaration_expansion::*;
pub(super) use declaration_table::*;
pub(super) use definition_validation::*;
pub(super) use expression_analysis::*;
pub(super) use function_memory::{
    argument_names_recorded_state, clause_keeps_recorded_arguments, predicates_reading_whole_state,
    reads_keep_recorded_arguments,
};
pub(super) use state_sharing::arrays_read_and_addressed;
pub(super) use type_validation::*;

/// Walk the binary connectives left to right without recursing on deep chains.
fn proposition_leaves(root: &SyntaxProposition) -> impl Iterator<Item = &SyntaxProposition> {
    let mut pending = vec![root];
    std::iter::from_fn(move || {
        loop {
            match pending.pop()? {
                SyntaxProposition::And(left, right)
                | SyntaxProposition::Or(left, right)
                | SyntaxProposition::Implies(left, right) => {
                    pending.push(right);
                    pending.push(left);
                }
                leaf => return Some(leaf),
            }
        }
    })
}
