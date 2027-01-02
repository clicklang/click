//! Build-time dependency checks for the incremental checking/search boundary.
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use syn::visit::Visit;
#[path = "proof_search_boundary.rs"]
pub(super) mod proof_search_boundary;
#[path = "read_construction.rs"]
pub(super) mod read_construction;

// Cargo sets cfg(test) on each test target, but its dependencies see only
// features. Recognize precisely the shared test-support guard as well.
fn test_only(attrs: &[syn::Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.path().is_ident("test")
            || (a.path().is_ident("cfg")
                && matches!(&a.meta, syn::Meta::List(m)
                    if matches!(m.tokens.to_string().as_str(),
                        "test" | r#"any (test , feature = "test-support")"#)))
    })
}

// Failure diagnostics and explicit memory inputs have narrowly reviewed entry points.
fn allowance(path: &str, function: &str, name: &str) -> usize {
    match (path, function, name) {
        // Only scope producers can bind a registered resource input. The
        // contract entry has separate caller and bound argument states.
        (
            "src/kernel/api/contract_certification.rs",
            "program_function_contract_entry_facts",
            "admit_memory_input",
        ) => 2,
        (
            "src/kernel/primitives/memory_equality_index.rs",
            "admit_memory_input",
            "admit_memory_input",
        )
        // A composition fact is an explicit resource input of the context
        // that assumes it. Only its admission registers it.
        | (
            "src/kernel/primitives/memory_equality_index.rs",
            "register_admitted_addresses",
            "register_admitted_addresses",
        )
        | (
            "src/kernel/primitives/memory_equality_index.rs",
            "admit",
            "register_admitted_addresses",
        )
        // Guard both entry helpers too. Otherwise a lookup could
        // indirectly admit the frame through either of them.
        | (
            "src/kernel/assumptions.rs",
            "with_prepared_resource_addresses",
            "with_prepared_resource_addresses" | "admit_memory_input",
        )
        | (
            "src/kernel/proof/facts.rs",
            "prepare_entry_resources",
            "prepare_entry_resources" | "with_prepared_resource_addresses" | "admit_memory_input",
        )
        | ("src/kernel/proof/execution.rs", "open_with_surface", "prepare_entry_resources")
        | (
            "src/kernel/proof/execution.rs",
            "open_with_surface" | "into_execution_core_with_environment",
            "admit_memory_input",
        )
        | (
            "src/kernel/api.rs",
            "execution_state_with_borrowed_contract_inputs",
            "admit_memory_input",
        )
        | (
            "src/kernel/api/contract_certification/contract_claims.rs",
            "prepare_closing_path",
            "admit_memory_input",
        )
        | (
            "src/surface/proof.rs",
            "initial_claim_context_with_caller_owner",
            "register_surface_entry",
        )
        | (
            "src/kernel/api/contract_certification.rs",
            "register_surface_entry",
            "register_surface_entry" | "admit_memory_input",
        )
        | (
            "src/surface/proof/proof_object/execution_entry.rs",
            "for_execution_frontier",
            "admit_memory_input",
        ) => 1,
        ("src/kernel/assumptions.rs", "diagnostic_fact_sample", "diagnostic_fact_sample") => 1,
        (
            "src/kernel/api/contract_certification/contract_claims.rs",
            "unproved_contract_path_condition",
            "diagnostic_fact_sample",
        ) => 1,
        (
            "src/surface/proof/fixed_state_proofs/conversion_conditions.rs",
            "consulted_premises",
            "diagnostic_fact_sample",
        ) => 1,
        (
            "src/surface/proof/cursor_execution.rs",
            "listed_context_pure_facts",
            "diagnostic_fact_sample",
        ) => 1,
        _ => 0,
    }
}

struct Boundary<'a> {
    path: &'a str,
    legacy_implementation: bool,
    function: String,
    counts: BTreeMap<(String, String), usize>,
    errors: Vec<String>,
}
impl Boundary<'_> {
    fn function_name(&self, name: &syn::Ident) -> String {
        let name = name.to_string();
        if !self.legacy_implementation {
            return name;
        }
        // Moving a legacy body must retain its existing operation-specific guards.
        match name.as_str() {
            "borrow_aliases" => "memory_range_aliases",
            "borrow_access" => "permits_memory_access_with_assumptions",
            "ownership_validity_candidates" => "owned_validity_candidates",
            "ownership_overlap" => "memory_ranges_proven_overlapping_with_separation",
            "owned_anchor_distinctness" => "pointers_distinct_by_owned_anchors",
            "composition_context" => "compositions_only",
            _ => return name,
        }
        .into()
    }
    fn ident(&mut self, name: &str) {
        let name = name.strip_prefix("r#").unwrap_or(name);
        if name == "prepare_independent_loop_exits"
            && self.path != "src/kernel/termination/inputs.rs"
            && self.path != "src/kernel/termination.rs"
        {
            self.errors.push(format!("{}: legacy loop preparation belongs only to the explicit independent-input adapter", self.path));
        }
        if self.path == "src/kernel/borrows.rs"
            && matches!(
                self.function.as_str(),
                "recover_stable_views_impl"
                    | "recover_returned_views"
                    | "recover_suspended_views"
                    | "restore_returned_escrows"
            )
            && matches!(
                name,
                "try_compose_into_valid_context_delaying_normalization"
                    | "try_compose_with_legacy_discovery_and_occurrences"
                    | "returned_boundary_conflict_with_legacy_discovery"
                    | "resume_legacy_discovery"
                    | "legacy_memory_boundary_conflict"
                    | "validity_error"
                    | "owned_occurrences_for_fact"
                    | "permitted_descriptions"
            )
        {
            self.errors.push(format!(
                "{}: escrow recovery must consume checked restoration evidence ({name})",
                self.path
            ));
        }
        if self.path == "src/kernel/primitives/memory_equality_index.rs"
            && self.function == "constant_owned_overlap"
            && name == "decide"
        {
            self.errors.push(format!(
                "{}: ownership endpoints require exact facts or direct indexed bounds",
                self.path
            ));
        }
        if ((self.path == "src/kernel/functions/mixed_return_resources.rs"
            && matches!(
                self.function.as_str(),
                "admit_clause"
                    | "finish"
                    | "finish_with_boundary"
                    | "take_returned_footprint"
                    | "admit"
                    | "finish_group"
                    | "retain_frontier"
            ))
            || self.path == "src/kernel/functions/return_admission.rs"
            || (self.path == "src/kernel/functions.rs"
                && matches!(
                    self.function.as_str(),
                    "produced_composite_frontier_conflict"
                        | "check_composite_frontier"
                        | "construct_composite_resource_body"
                        | "recover_candidate_stable_view_resources"
                )))
            && matches!(
                name,
                "try_compose_with_legacy_discovery_and_occurrences"
                    | "returned_boundary_conflict_with_legacy_discovery"
                    | "resume_legacy_discovery"
                    | "legacy_memory_boundary_conflict"
                    | "validity_error"
            )
        {
            self.errors.push(format!("{}: {} must construct ownership partitions and check only bounded boundaries ({name})", self.path, self.function));
        }
        if (self.path == "src/kernel/functions/mixed_return_resources.rs"
            && self.function == "build"
            && name == "normalized")
            || (self.path == "src/kernel/functions.rs"
                && self.function == "recover_candidate_stable_view_resources"
                && matches!(
                    name,
                    "permitted_descriptions"
                        | "view_occurrences_for_fact"
                        | "canonical_pointer"
                        | "exact_pointer_aliases"
                        | "pointer_alias_class"
                ))
        {
            self.errors.push(format!("{}: {} must consume selected return evidence without ownership rediscovery ({name})", self.path, self.function));
        }
        if ((self.path == "src/kernel/functions/mixed_return_resources.rs"
            && self.function == "project_return_resource_cores")
            || self.path == "src/kernel/functions/return_admission.rs"
            || (self.path == "src/kernel/functions.rs"
                && matches!(
                    self.function.as_str(),
                    "produced_composite_frontier_conflict" | "check_composite_frontier"
                )))
            && matches!(
                name,
                "expand_composite_resource_fact"
                    | "expand_composite_resource_fact_with_children"
                    | "checked_expand_composite_resource_fact_with_children"
                    | "expand_all_composite_resource_facts"
                    | "expand_all_composite_resource_facts_at_state"
                    | "checked_expand_all_composite_resource_facts_at_state"
                    | "construct_composite_resource_body"
                    | "try_construct"
            )
        {
            self.errors.push(format!(
                "{}: {} must consume carried family evidence without reconstructing a returned body ({name})",
                self.path, self.function
            ));
        }
        if self.path == "src/kernel/functions/mixed_return_resources.rs"
            && self.function == "project_return_resource_cores"
            && matches!(name, "owned_occurrences_for_fact" | "occurrences_for_fact")
        {
            self.errors.push(format!(
                "{}: return projection must select the supplied occurrence, not enumerate equal descriptions ({name})",
                self.path
            ));
        }
        if ((self.path == "src/surface/proof/proof_object/splits_and_scopes.rs"
            && self.function == "begin_have")
            || (self.path == "src/surface/proof/proof_object/outcomes_and_focus.rs"
                && self.function == "begin_contract_claim")
            || (self.path == "src/surface/proof/proof_object/scope.rs"
                && matches!(
                    self.function.as_str(),
                    "join"
                        | "join_inner"
                        | "close_open_scope_from"
                        | "join_nested"
                        | "join_nested_result"
                ))
            || (self.path == "src/surface/proof/proof_object/execution_joins.rs"
                && matches!(
                    self.function.as_str(),
                    "split_focused_execution_branch"
                        | "frontier_branch_entries"
                        | "join_focused_execution_split"
                        | "execution_frontier_is_switch"
                ))
            || (self.path == "src/surface/proof/proof_object/splits_and_scopes.rs"
                && self.function == "split_focused_execution_if"))
            && (matches!(name, "ProofDriver" | "ProofSearch" | "DriveProof")
                || proof_search_boundary::TARGETS
                    .lines()
                    .any(|target| target == name)
                || proof_search_boundary::is_driver_method(name))
        {
            self.errors.push(format!(
                "{}: {} must report obligations, not schedule proofs or search ({name})",
                self.path, self.function
            ));
        }
        if self.path == "src/surface/proof/proof_object/splits_and_scopes.rs"
            && self.function == "apply_execution_if_with"
            && matches!(name, "FnOnce" | "apply_then" | "apply_else")
        {
            self.errors
                .push("execution branch primitives must not run proof-script callbacks".into());
        }
        if self.path == "src/surface/proof/driver/obligations.rs"
            && self.function == "prove_obligations_by_solve_or_name_the_first_missed"
            && matches!(
                name,
                "try_solve_closure_with_facts"
                    | "try_direct_caller_requirement_closure"
                    | "Witness"
                    | "try_deduce"
            )
        {
            self.errors.push(format!(
                "{}: implicit obligations must use ordinary solve, not a private strategy ({name})",
                self.path
            ));
        }

        if self.path == "src/kernel/borrows.rs"
            && self.function == "has_active_memory_borrows"
            && matches!(
                name,
                "iter"
                    | "values"
                    | "keys"
                    | "collect"
                    | "any"
                    | "all"
                    | "fold"
                    | "count"
                    | "borrows"
                    | "scopes"
                    | "unindexed_memory"
                    | "active_memory_index"
                    | "cache_memory_index"
                    | "borrow_protects_memory"
            )
        {
            self.errors.push(format!(
                "{}: {}: memory-borrow presence must read the maintained count ({name})",
                self.path, self.function
            ));
        }
        if self.path == "src/kernel/borrows.rs"
            && matches!(
                self.function.as_str(),
                "permits_memory_access_with_assumptions"
                    | "conflicting_memory_borrow"
                    | "first_active_memory_overlap"
                    | "first_active_memory_overlap_with_assumptions"
            )
            && matches!(
                name,
                "active_memory_overlaps" | "active_memory_overlaps_with_assumptions"
            )
        {
            self.errors.push(format!(
                "{}: {}: write checks must select a conflict witness, not collect borrows ({name})",
                self.path, self.function
            ));
        }
        if self.path == "src/kernel/borrows.rs"
            && matches!(
                self.function.as_str(),
                "first_active_memory_overlap" | "first_active_memory_overlap_with_assumptions"
            )
            && matches!(
                name,
                "collect"
                    | "with_value"
                    | "flat_map"
                    | "filter"
                    | "find"
                    | "find_map"
                    | "for_each"
                    | "fold"
            )
        {
            self.errors.push(format!(
                "{}: {}: indexed conflict selection must not enumerate borrow buckets ({name})",
                self.path, self.function
            ));
        }
        if self.path == "src/kernel/primitives/memory_state.rs"
            && matches!(
                self.function.as_str(),
                "borrow_preserving_havoc_keeps_cell" | "borrow_preserving_havoc_keeps_run"
            )
            && matches!(
                name,
                "permits_memory_access"
                    | "permits_memory_access_with_assumptions"
                    | "active_memory_overlaps"
            )
        {
            self.errors.push(format!(
                "{}: {}: cache retention must not search borrow protection ({name})",
                self.path, self.function
            ));
        }
        if self.path == "src/kernel/borrows.rs"
            && self.function == "has_indexed_memory_overlap"
            && matches!(
                name,
                "iter"
                    | "collect"
                    | "unindexed_memory"
                    | "permits_memory_access"
                    | "permits_memory_access_with_assumptions"
                    | "active_memory_overlaps"
                    | "protected_range_proven_overlapping"
            )
        {
            self.errors.push(format!(
                "{}: {}: cache protection must use interval bucket occupancy ({name})",
                self.path, self.function
            ));
        }
        if self.path == "src/kernel/primitives/resource_algebra.rs"
            && self.function == "constant_memory_overlap"
            && matches!(
                name,
                "iter"
                    | "collect"
                    | "find"
                    | "find_map"
                    | "filter"
                    | "flat_map"
                    | "for_each"
                    | "exact_pointer_aliases"
                    | "exact_pointer_offset_aliases"
                    | "memory_ranges_proven_overlapping"
                    | "memory_ranges_proven_overlapping_without_aliases"
                    | "facts"
            )
        {
            self.errors.push(format!(
                "{}: {}: constant overlap must compare explicit byte coordinates ({name})",
                self.path, self.function
            ));
        }
        if self.path == "src/kernel/primitives/resource_algebra.rs"
            && self.function == "has_owned_memory_outside_block"
            && matches!(
                name,
                "iter"
                    | "collect"
                    | "find"
                    | "find_map"
                    | "filter"
                    | "flat_map"
                    | "for_each"
                    | "exact_pointer_aliases"
                    | "exact_pointer_offset_aliases"
                    | "owned_validity_candidates"
                    | "facts"
            )
        {
            self.errors.push(format!(
                "{}: {}: owner absence must use cached block counts ({name})",
                self.path, self.function
            ));
        }
        if self.path == "src/kernel/primitives/resource_algebra.rs"
            && self.function == "owned_validity_candidates"
            && matches!(name, "memory_by_base" | "memory_by_block")
        {
            self.errors.push(format!(
                "{}: {}: ownership validity must select owner-only buckets ({name})",
                self.path, self.function
            ));
        }
        if self.path == "src/kernel/borrows.rs"
            && matches!(
                name,
                "has_other_directly_supporting_owned_entry"
                    | "changed_facts_since"
                    | "descends_from"
            )
        {
            self.errors.push(format!("{}: {}: borrow sources must retain split origins, not reconstruct them by search or history ({name})", self.path, self.function));
        }
        if self.path == "src/kernel/borrows.rs"
            && (name == "view_occurrences_for_fact"
                || name == "with_coalesced_owned_memory"
                || (matches!(
                    self.function.as_str(),
                    "bound_view_candidate" | "select_bound_view"
                ) && matches!(
                    name,
                    "find" | "find_map" | "filter" | "filter_map" | "collect"
                )))
        {
            self.errors.push(format!("{}: {}: borrow binding selection must nominate an indexed identity, not scan observations ({name})", self.path, self.function));
        }
        if ((self.path == "src/kernel/loops.rs" && self.function == "loop_body_resource_context")
            || (self.path == "src/kernel/borrows.rs"
                && self.function == "attach_to_inserted_views"))
            && (matches!(name, "view_occurrences_for_fact" | "find" | "find_map")
                || (self.function == "attach_to_inserted_views" && name == "facts"))
        {
            self.errors.push(format!("{}: {}: loop binding handoff must retain producer occurrences, not rediscover views ({name})", self.path, self.function));
        }
        if ((self.path == "src/kernel/borrows.rs" && self.function == "recover_stable_views_impl")
            || (self.path == "src/kernel/functions.rs"
                && matches!(
                    self.function.as_str(),
                    "recover_candidate_stable_view_resources"
                        | "evaluate_contract_return_resources"
                )))
            && (matches!(
                name,
                "normalized_around_facts"
                    | "try_compose_with_fact_with_occurrence"
                    | "try_compose_with_facts_delaying_normalization"
                    | "try_compose_with_facts_delaying_normalization_with_occurrences"
            ) || (self.function == "recover_candidate_stable_view_resources"
                && name == "facts"))
        {
            self.errors.push(format!(
                "{}: {}: call completion must insert the recorded delta without scanning or normalizing the caller frame ({name})",
                self.path, self.function
            ));
        }
        if self.path == "src/kernel/loops.rs"
            && self.function == "with_loop_frame_resources"
            && matches!(name, "owned_memory_facts" | "memory_facts_in_block")
        {
            self.errors.push(format!("{}: {}: explicit loop frames must select scalar blocks and their owned occurrences ({name})", self.path, self.function));
        }
        if self.path == "src/kernel/primitives/resource_algebra.rs"
            && self.function == "has_no_explicit_memory_for_local_storage"
            && matches!(
                name,
                "iter"
                    | "collect"
                    | "find"
                    | "find_map"
                    | "memory_fact_candidates"
                    | "view_occurrences_for_fact"
            )
        {
            self.errors.push(format!(
                "{}: {}: local-storage classification must use indexed absence evidence ({name})",
                self.path, self.function
            ));
        }
        if self.path == "src/kernel/primitives/resource_algebra.rs"
            && self.function == "constant_owned_neighbors"
            && matches!(
                name,
                "collect"
                    | "find"
                    | "find_map"
                    | "filter"
                    | "flat_map"
                    | "for_each"
                    | "owned_validity_candidates"
                    | "memory_fact_candidates"
                    | "normalized_memory_suppliers"
                    | "facts"
            )
        {
            self.errors.push(format!(
                "{}: {}: owner neighbours must use fixed tree/end probes ({name})",
                self.path, self.function
            ));
        }
        if self.path == "src/kernel/functions.rs"
            && matches!(
                name,
                "add_normalized_verified_ensure_facts" | "resolve_load_along_memory_derivations"
            )
        {
            self.errors.push(format!(
                "{}: {}: call postconditions must not derive constants by implicit memory-history reasoning ({name})",
                self.path, self.function
            ));
        }
        if self.path == "src/kernel/functions.rs" && name == "with_coalesced_owned_memory" {
            self.errors.push(format!(
                "{}: {}: call preparation must not search fragment coverage",
                self.path, self.function
            ));
        }
        if self.path == "src/kernel/primitives/resource_algebra.rs"
            && matches!(
                self.function.as_str(),
                "directly_supporting_memory_fact"
                    | "constant_relative_byte_endpoints"
                    | "constant_memory_coordinates"
                    | "constant_owned_neighbors_at_exact_alias"
                    | "consume_unit_owned_memory"
                    | "consume_symbolic_partition"
                    | "memory_range_definitely_shorter"
                    | "reserve_owned_memory_fragments_impl"
            )
            && matches!(
                name,
                "iter"
                    | "collect"
                    | "find"
                    | "find_map"
                    | "normalized_memory_suppliers"
                    | "with_coalesced_owned_memory"
            )
        {
            self.errors.push(format!(
                "{}: {}: memory support must use indexed suppliers ({name})",
                self.path, self.function
            ));
        }
        if self.path == "src/kernel/primitives/resource_algebra.rs"
            && matches!(
                self.function.as_str(),
                "without_selected_fact_with_origins"
                    | "has_indexed_view_witness"
                    | "indexed_view_witness"
            )
            && matches!(
                name,
                "iter"
                    | "find"
                    | "find_map"
                    | "collect"
                    | "normalized_memory_suppliers"
                    | "without_fact_incrementally"
            )
        {
            self.errors.push(format!(
                "{}: {}: selected consumption must use the supplied occurrence ({name})",
                self.path, self.function
            ));
        }
        if self.path == "src/kernel/primitives/resource_algebra.rs"
            && self.function == "origin_of"
            && matches!(
                name,
                "iter" | "find" | "find_map" | "filter" | "filter_map" | "collect"
            )
        {
            self.errors.push(format!(
                "{}: {}: split origin lookup must read a direct identity ({name})",
                self.path, self.function
            ));
        }
        if self.path == "src/kernel/primitives/resource_algebra.rs"
            && self.function == "direct_nonmemory_support_entry"
            && matches!(
                name,
                "find"
                    | "find_map"
                    | "filter"
                    | "filter_map"
                    | "flat_map"
                    | "collect"
                    | "direct_match_candidates_for"
                    | "related_pointer_roots"
            )
        {
            self.errors.push(format!("{}: {}: owned support must select an indexed witness, not search a candidate bucket ({name})", self.path, self.function));
        }
        if self.path == "src/kernel/primitives/resource_algebra.rs"
            && self.function == "directly_supporting_owned_entry_with_separation"
            && matches!(
                name,
                "iter" | "find" | "find_map" | "filter" | "filter_map" | "flat_map" | "collect"
            )
        {
            self.errors.push(format!("{}: {}: single-owner support must select one supplier, not enumerate fragments ({name})", self.path, self.function));
        }
        if self.path == "src/kernel/primitives/memory_equality_index.rs"
            && self.function == "single_supplier"
            && matches!(
                name,
                "signed_order_bound_entries"
                    | "get_greater_than"
                    | "find"
                    | "find_map"
                    | "filter"
                    | "filter_map"
                    | "flat_map"
                    | "collect"
            )
        {
            self.errors.push(format!("{}: {}: whole-range supplier selection must not search a fragment or premise frontier ({name})", self.path, self.function));
        }
        if self.path.starts_with("src/kernel/") && name == "PropositionSearch" {
            self.errors.push(format!(
                "{}: {}: checking must not depend on Surface planning ({name})",
                self.path, self.function
            ));
        }
        if (self.path == "src/kernel/equality_graph/evidence.rs"
            && self.function == "direct_scalar_constant"
            && matches!(
                name,
                "scalar_evidence_inputs"
                    | "scalar_evidence_class"
                    | "scalar_evidence_class_view"
                    | "recorded_equality_class"
                    | "recorded_equality_class_view"
                    | "scalar_evidence_derivation"
            ))
            || (self.path == "src/kernel/assumptions/memory_reasoning.rs"
                && matches!(
                    self.function.as_str(),
                    "written_base_spellings"
                        | "owned_store_footprint"
                        | "access_owned_apart_from_store"
                )
                && matches!(
                    name,
                    "pointer_alias_class"
                        | "exact_pointer_aliases"
                        | "base_spellings_through_aliases"
                ))
        {
            self.errors.push(format!("{}: {}: direct checking must use written equality/address premises, not discover alias paths ({name})", self.path, self.function));
        }
        if self.path == "src/kernel/assumptions/memory_reasoning.rs"
            && matches!(
                self.function.as_str(),
                "owned_store_footprint"
                    | "store_members_in"
                    | "access_owned_apart_from_store"
                    | "parameter_store_partition"
                    | "parameter_partition_cell_base"
            )
            && matches!(
                name,
                "owned_memory_members_with_base"
                    | "memory_members_with_base"
                    | "owned_member_holding_access"
                    | "listed_under"
                    | "listed_under_members"
                    | "listed_under_anchors"
            )
        {
            self.errors.push(format!("{}: {}: automatic store ownership must select singleton buckets, not enumerate members or compositions ({name})", self.path, self.function));
        }
        if self.path == "src/kernel/primitives/memory_state.rs"
            && self.function == "without_possible_aliasing_cells"
            && matches!(
                name,
                "owned_composition_store_separated_evidence"
                    | "owned_composition_store_separated_evidence_impl"
                    | "pointers_proven_disjoint_by_explicit_range_for_memory_resolution"
                    | "pointers_directly_disjoint_by_range"
                    | "pointers_proven_distinct_for_memory_resolution"
            )
        {
            self.errors.push(format!("{}: {}: store preservation must not retry general composition or range search ({name}); supply separation and transport explicitly", self.path, self.function));
        }
        if self.path == "src/kernel/reasoning/memory_resolution.rs"
            && ((self.function == "one_element_gap_separates_bytes"
                && matches!(
                    name,
                    "proves_recorded_signed_order" | "decide" | "signed_order_bound_entries"
                ))
                || (matches!(
                    self.function.as_str(),
                    "run_slots_kept_by_store" | "run_has_direct_store_separation"
                ) && matches!(
                    name,
                    "typed_ranges_disjoint_from_pointer_evidence"
                        | "typed_range_disjoint_from_pointer_evidence"
                        | "PerSlot"
                        | "AskWithin"
                )))
        {
            self.errors.push(format!("{}: {}: automatic store geometry requires direct facts and compact interval decisions ({name})", self.path, self.function));
        }
        if self.path == "src/kernel/reasoning/memory_resolution.rs"
            && self.function == "pointers_directly_distinct_for_store"
            && matches!(
                name,
                "pointers_proven_distinct_for_memory_resolution"
                    | "pointers_proven_distinct_for_memory_resolution_unmemoized"
                    | "pointer_offsets_equal_for_memory_resolution"
                    | "pointer_offsets_with_common_base_proven_distinct_for_memory_resolution"
                    | "pointers_proven_disjoint_by_explicit_range_for_memory_resolution"
                    | "exact_pointer_aliases"
                    | "proves_recorded_signed_order"
                    | "decide"
            )
        {
            self.errors.push(format!(
                "{}: {}: store distinctness must use direct evidence, not general search ({name})",
                self.path, self.function
            ));
        }
        if matches!(name, "exact_pointer_aliases" | "pointer_spellings")
            && matches!(
                (self.path, self.function.as_str()),
                (
                    "src/kernel/assumptions.rs",
                    "memory_loadable_related_candidates"
                ) | (
                    "src/kernel/assumptions/memory_reasoning.rs",
                    "proves_memory_loadable_inner"
                        | "has_memory_read_defined_evidence"
                        | "kept_memory_range_holding_access"
                )
            )
        {
            self.errors.push(format!(
                "{}: {}: checked view lookup must use indexed coordinates, not alias enumeration ({name})",
                self.path, self.function
            ));
        }
        if self.path == "src/kernel/functions.rs"
            && matches!(
                self.function.as_str(),
                "composite_definition_facts_hold" | "composite_view_body_fact_is_established"
            )
            && matches!(
                name,
                "exact_pointer_aliases"
                    | "exact_pointer_offset_aliases"
                    | "pointer_spellings"
                    | "exact_uint64_equalities"
                    | "body_fact_is_established_through_a_pointer_alias"
                    | "resource_body_fact_is_established"
            )
        {
            self.errors.push(format!(
                "{}: {}: composite view body checks require established facts ({name})",
                self.path, self.function
            ));
        }
        if matches!(
            name,
            "bitvector_equality_class"
                | "bitvector_equality_class_view"
                | "scalar_evidence_class"
                | "scalar_evidence_class_view"
                | "recorded_equality_class"
                | "recorded_equality_class_view"
                | "exact_offset_aliases"
                | "condition_match_keys_for_spellings"
        ) && matches!(
            (self.path, self.function.as_str()),
            (
                "src/kernel/assumptions/condition_reasoning/decision.rs",
                "has_condition_fact" | "decide_by_equivalent_order"
            ) | (
                "src/kernel/assumptions/condition_reasoning/selected_conditions.rs",
                "indexed_matching_condition_fact_for_memory_resolution"
            )
        ) {
            self.errors.push(format!("{}: {}: checked conditions must use indexed truth or selected premises, not alias enumeration ({name})", self.path, self.function));
        }
        if self.path == "src/kernel/assumptions/memory_reasoning.rs"
            && self.function == "kept_memory_range_holding_access"
            && matches!(
                name,
                "owned_memory_members_in_block"
                    | "memory_members_with_base"
                    | "kept_range_bases_proven_equal"
            )
        {
            self.errors.push(format!(
                "{}: {}: kept-frame fallback requires indexed selection ({name})",
                self.path, self.function
            ));
        }
        if self.path == "src/kernel/assumptions.rs"
            && ((matches!(
                self.function.as_str(),
                "provenance_equal" | "bounds_owners_equal"
            ) && name == "direct_aliases")
                || (self.function == "known_value_of_framed_pointer_read"
                    && name == "exact_pointer_aliases"))
        {
            self.errors.push(format!("{}: {}: checked provenance requires indexed equality or a singleton source ({name})", self.path, self.function));
        }
        if self.path.starts_with("src/kernel/") && name == "condition_facts_with_side" {
            self.errors.push(format!("{}: {}: checked equality/order queries require indexed summaries or selected witnesses ({name})", self.path, self.function));
        }
        if self.path == "src/kernel/assumptions/condition_reasoning/overflow_intervals.rs"
            && matches!(
                name,
                "upper_bounds_for_search"
                    | "lower_bounds_for_search"
                    | "chained_signed_constant_bound"
                    | "exact_signed_order_bounds"
                    | "exact_signed_order_bounds_for_key"
            )
        {
            self.errors.push(format!(
                "{}: {}: checked intervals cannot enumerate symbolic order components ({name})",
                self.path, self.function
            ));
        }
        if self.path == "src/kernel/assumptions/condition_reasoning/decision.rs"
            && matches!(
                self.function.as_str(),
                "signed_constant_evidence" | "indexed_exact_int32_constant"
            )
            && matches!(name, "signed_order_bound_entries" | "exact_literal_sources")
        {
            self.errors.push(format!("{}: {}: constant equality evidence requires selected extrema or a singleton source ({name})", self.path, self.function));
        }
        if self.path == "src/kernel/primitives/resource_algebra.rs"
            && matches!(
                name,
                "MemoryAccessCandidates" | "access_entries" | "indexed_access_entries"
            )
        {
            self.errors.push(format!("{}: {}: checked access requires one SelectedMemoryAccess, not candidate enumeration ({name})", self.path, self.function));
        }
        if name == "memory_loadable_candidates" {
            self.errors.push(format!(
                "{}: {}: whole-block loadability enumeration is test-only; select a source in planning",
                self.path, self.function
            ));
        }
        if self.path.starts_with("src/kernel/")
            && !self.path.starts_with("src/kernel/search/")
            && matches!(
                name,
                "search_memory_loadable_candidates_for_base"
                    | "search_memory_read_defined_candidates"
            )
            && !(self.path == "src/kernel/assumptions.rs" && self.function == name)
        {
            self.errors.push(format!(
                "{}: {}: ambiguous loadability buckets require planning ({name})",
                self.path, self.function
            ));
        }
        if self.path == "src/surface/proof/cursor_execution.rs"
            && self.function == "listed_context_pure_facts"
            && name == "pure_facts"
        {
            self.errors
                .push("step refusal must use the bounded diagnostic sampler".into());
        }
        if self.path == "src/surface/proof/fixed_state_proofs/conversion_conditions.rs"
            && matches!(
                name,
                "PropositionSearch" | "proves" | "derive_proposition" | "pure_facts"
            )
        {
            self.errors
                .push("conversion refusals must not search or scan the ambient context".into());
        }
        if matches!(
            name,
            "diagnostic_fact_sample"
                | "admit_memory_input"
                | "with_prepared_resource_addresses"
                | "prepare_entry_resources"
                | "register_surface_entry"
                | "register_admitted_addresses"
        ) {
            *self
                .counts
                .entry((self.function.clone(), name.into()))
                .or_default() += 1;
        }
    }
    fn surface_dependency(&mut self) {
        if self.path.starts_with("src/kernel/") {
            self.errors.push(format!(
                "{}: {}: checking must not depend on Surface modules",
                self.path, self.function
            ));
        }
    }
    fn tokens(&mut self, tokens: proc_macro2::TokenStream) {
        for token in tokens {
            match token {
                proc_macro2::TokenTree::Ident(id) => {
                    if id == "surface" {
                        self.surface_dependency();
                    }
                    self.ident(&id.to_string());
                }
                proc_macro2::TokenTree::Group(group) => self.tokens(group.stream()),
                _ => (),
            }
        }
    }
}
impl<'ast> Visit<'ast> for Boundary<'_> {
    fn visit_item(&mut self, item: &'ast syn::Item) {
        let attrs: &[syn::Attribute] = match item {
            syn::Item::Mod(i) => &i.attrs,
            syn::Item::Fn(i) => &i.attrs,
            syn::Item::Impl(i) => &i.attrs,
            syn::Item::Use(i) => &i.attrs,
            syn::Item::Macro(i) => &i.attrs,
            _ => &[],
        };
        if !test_only(attrs) {
            syn::visit::visit_item(self, item);
        }
    }
    fn visit_item_fn(&mut self, item: &'ast syn::ItemFn) {
        let name = self.function_name(&item.sig.ident);
        let previous = std::mem::replace(&mut self.function, name);
        syn::visit::visit_item_fn(self, item);
        self.function = previous;
    }
    fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
        if test_only(&item.attrs) {
            return;
        }
        let name = self.function_name(&item.sig.ident);
        let previous = std::mem::replace(&mut self.function, name);
        syn::visit::visit_impl_item_fn(self, item);
        self.function = previous;
    }
    fn visit_path(&mut self, path: &'ast syn::Path) {
        if path.segments.len() > 1 && path.segments.iter().any(|s| s.ident == "surface") {
            self.surface_dependency();
        }
        syn::visit::visit_path(self, path);
    }
    fn visit_use_path(&mut self, path: &'ast syn::UsePath) {
        if path.ident == "surface" {
            self.surface_dependency();
        }
        syn::visit::visit_use_path(self, path);
    }
    fn visit_use_name(&mut self, name: &'ast syn::UseName) {
        if name.ident == "surface" {
            self.surface_dependency();
        }
        syn::visit::visit_use_name(self, name);
    }
    fn visit_use_rename(&mut self, name: &'ast syn::UseRename) {
        if name.ident == "surface" {
            self.surface_dependency();
        }
        syn::visit::visit_use_rename(self, name);
    }
    fn visit_ident(&mut self, id: &'ast proc_macro2::Ident) {
        self.ident(&id.to_string());
    }
    fn visit_macro(&mut self, mac: &'ast syn::Macro) {
        self.visit_path(&mac.path);
        if self.path.starts_with("src/kernel/") && mac.path.is_ident("include") {
            self.errors.push(format!(
                "{}: use an audited module declaration instead of include! in checking",
                self.path
            ));
        }
        self.tokens(mac.tokens.clone());
    }
    // Documentation and cfg token text are not dependencies.
    fn visit_attribute(&mut self, _: &'ast syn::Attribute) {}
}

pub fn check_source(path: &str, source: &str) -> Result<syn::File, Vec<String>> {
    let file = syn::parse_file(source)
        .map_err(|e| vec![format!("{path}: cannot audit Rust source: {e}")])?;
    let legacy_origin = path
        .strip_suffix("/legacy_search.rs")
        .map(|parent| format!("{parent}.rs"));
    let legacy_implementation = legacy_origin.is_some();
    let path = legacy_origin.as_deref().unwrap_or(path);
    let mut boundary = Boundary {
        path,
        legacy_implementation,
        function: String::new(),
        counts: BTreeMap::new(),
        errors: Vec::new(),
    };
    boundary.visit_file(&file);
    for ((function, name), count) in &boundary.counts {
        let allowed = allowance(path, function, name);
        if *count > allowed {
            boundary.errors.push(format!("{path}: {function}: {name} has {count} references (reviewed allowance {allowed}); use indexed checking, explicit premises, or a capability-gated planner"));
        }
    }
    if boundary.errors.is_empty() {
        Ok(file)
    } else {
        Err(boundary.errors)
    }
}

fn external_modules(
    items: &[syn::Item],
    dir: &Path,
    source_dir: &Path,
    result: &mut Vec<(PathBuf, PathBuf)>,
) {
    for item in items {
        let syn::Item::Mod(module) = item else {
            continue;
        };
        if test_only(&module.attrs) {
            continue;
        }
        let name = module.ident.to_string();
        if let Some((_, items)) = &module.content {
            external_modules(items, &dir.join(&name), &dir.join(&name), result);
        } else {
            let explicit = module.attrs.iter().find_map(|a| {
                if !a.path().is_ident("path") {
                    return None;
                }
                match &a.meta {
                    syn::Meta::NameValue(value) => match &value.value {
                        syn::Expr::Lit(syn::ExprLit {
                            lit: syn::Lit::Str(s),
                            ..
                        }) => Some(source_dir.join(s.value())),
                        _ => None,
                    },
                    _ => None,
                }
            });
            let path = explicit.unwrap_or_else(|| {
                let flat = dir.join(format!("{name}.rs"));
                if flat.exists() {
                    flat
                } else {
                    dir.join(&name).join("mod.rs")
                }
            });
            let children = if path.file_name().is_some_and(|n| n == "mod.rs") {
                path.parent().unwrap().to_path_buf()
            } else {
                path.with_extension("")
            };
            result.push((path, children));
        }
    }
}

/// Follow actual module declarations, including inline modules; test-only
/// modules are skipped by cfg, not by filename conventions.
pub fn check_tree(root: &Path, relative: &str) -> Result<(), Vec<String>> {
    let root = root
        .canonicalize()
        .map_err(|e| vec![format!("{}: {e}", root.display())])?;
    let start = root.join(relative);
    let directory = if start.file_name().is_some_and(|name| name == "mod.rs") {
        start.parent().unwrap().to_path_buf()
    } else {
        start.with_extension("")
    };
    let mut pending = vec![(start.clone(), directory)];
    let mut errors = Vec::new();
    let mut read_constructions = BTreeMap::new();
    while let Some((path, dir)) = pending.pop() {
        let path = path
            .canonicalize()
            .map_err(|e| vec![format!("{}: {e}", path.display())])?;
        println!("cargo:rerun-if-changed={}", path.display());
        let relative = path
            .strip_prefix(&root)
            .unwrap()
            .to_string_lossy()
            .replace('\\', "/");
        let source =
            std::fs::read_to_string(&path).map_err(|e| vec![format!("{relative}: {e}")])?;
        match check_source(&relative, &source) {
            Ok(file) => {
                if let Err(found) = proof_search_boundary::check(&relative, &file) {
                    errors.extend(found);
                }
                for (form, constructions) in read_construction::count(&file) {
                    read_constructions.insert((relative.clone(), form), constructions);
                }
                external_modules(&file.items, &dir, path.parent().unwrap(), &mut pending);
            }
            Err(found) => errors.extend(found),
        }
    }
    read_constructions_by_tree()
        .lock()
        .unwrap()
        .extend(read_constructions);
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

/// The read-construction counts of every tree checked so far.
fn read_constructions_by_tree()
-> &'static std::sync::Mutex<BTreeMap<(String, read_construction::Form), usize>> {
    static COUNTS: std::sync::OnceLock<
        std::sync::Mutex<BTreeMap<(String, read_construction::Form), usize>>,
    > = std::sync::OnceLock::new();
    COUNTS.get_or_init(Default::default)
}

/// Checks the read-construction ratchet over every tree checked so far.
pub fn check_read_constructions() -> Result<(), Vec<String>> {
    read_construction::check(&read_constructions_by_tree().lock().unwrap())
}
