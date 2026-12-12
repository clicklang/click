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
mod type_validation;
use algebraic_types::*;
pub(in crate::surface) use algebraic_types::{
    instantiate_field_type, resource_match_arm_scopes, resource_unmatched_body_scope,
};
pub(in crate::surface) use constructor_inference::unapplied_constructor_message;
pub(super) use declaration_expansion::*;
pub(super) use declaration_table::*;
pub(super) use definition_validation::*;
pub(super) use expression_analysis::*;
pub(super) use type_validation::*;
