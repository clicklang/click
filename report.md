# Nightly 2026-11-29 at 9d0136816749

Run: https://github.com/clicklang/click/actions/runs/46277407211
**7 failing**: 3 new, 4 persisting; 0 fixed since f0275fe6564e

| Job or phase | Result | Time |
|---|---|---|
| job `slow-tests` | cancelled | |
| job `expansion-audit` | cancelled | |
| job `raise-lower-audit` | cancelled | |
| job `fact-stability-audit` | cancelled | |
| `clippy` | exit 101 | 3m06s |
| `tests` | exit 101 | 4m06s |

## New failures

| Check | First line | Reproduce |
|---|---|---|
| job `expansion-audit` | the `expansion-audit` job ended `cancelled` without recording a failing check; see the run log | `scripts/check.sh --audit expansion` |
| job `fact-stability-audit` | the `fact-stability-audit` job ended `cancelled` without recording a failing check; see the run log | `scripts/check.sh --audit fact-stability` |
| job `raise-lower-audit` | the `raise-lower-audit` job ended `cancelled` without recording a failing check; see the run log | `scripts/check.sh --audit raise-lower` |

## Failures sharing a diagnostic

- 3 × the `…` job ended `…` without recording a failing check; see the run log: `expansion-audit`, `fact-stability-audit`, `raise-lower-audit`

## Persisting failures

| Check | First line | Reproduce |
|---|---|---|
| clippy `clippy` | cargo clippy exited with 101 | `cargo clippy --all-targets -- -D warnings` |
| example `rbtree/rbtree-augmented` | sidecar `examples/rbtree/rbtree-augmented/rbtree_size_insert.click` failed: `__rb_insert.contract` proof step implicit step (implicit tail): `__rb_insert.contract` path 0, tactic 9: checked outcome `implicit tail` search did not retain a complete proof for `__rb_insert.ensures_0` | `RUST_MIN_STACK=8388608 CLICK_EXAMPLE=rbtree/rbtree-augmented cargo test --test examples -- --exact example_projects` |
| example `rbtree/rbtree-erase` | sidecar `examples/rbtree/rbtree-erase/rbtree_erase_callbacks.click` failed: contract closing for `"rb_erase.c"::rb_set_parent.ensures_1`: the kernel lowering produced no path: every evaluation path ended in a runtime error: integer-to-pointer cast requires an unchanged pointer representation, a rec… | `RUST_MIN_STACK=8388608 CLICK_EXAMPLE=rbtree/rbtree-erase cargo test --test examples -- --exact example_projects` |
| example `string-get-size` | sidecar `examples/string-get-size/string_get_size.click` failed: `string_get_size.contract` tactic 24 (`loop`), `maintain` tactic 11: `have` failed for `remainder &lt;= 1023u32`: `string_get_size.contract` proof step tactic 154 &gt; have body tactic 1: `solve` failed for `string_get_size.contract`: could… | `RUST_MIN_STACK=8388608 CLICK_EXAMPLE=string-get-size cargo test --test examples -- --exact example_projects` |

## Failing last night, not run tonight

- `audit:/tmp/click-rust-fixture-65198-0/borrow.click:65:5`
- `audit:/tmp/click-rust-fixture-76358-0/borrow.click:32:5`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert.click`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_context_double_far_rotation.click`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_mirrored_context_double_far_rotation.click`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_recompute_model.click`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_rotate_model.click`
- `audit:examples/rbtree/rbtree-erase/rbtree_erase_callbacks.click`
- `audit:examples/rbtree/rbtree-erase/rbtree_erase_color_flips_red_all.click`
- `audit:examples/string-get-size/string_get_size.click`
- `audit:mdtests/cpp_class_object_state.md:37:1`
- `audit:mdtests/cpp_class_subclass_inherits_a_method_it_keeps.md:53:1`
- `audit:mdtests/cpp_class_subclass_local_object_packs_itself.md:54:1`
- `audit:mdtests/cpp_class_subclass_local_object_packs_itself.md:56:1`
- `audit:mdtests/cpp_class_subclass_override_keeps_the_interface.md:45:1`
- `audit:mdtests/cpp_generic_class_state_in_a_resource.md:133:17`
- `audit:mdtests/cpp_generic_stack_is_a_container.md:114:17`
- `audit:mdtests/cpp_generic_stack_is_a_container.md:154:5`
- `audit:mdtests/cpp_generic_stack_is_a_container.md:180:13`
- `audit:mdtests/cpp_generic_stack_is_a_container.md:240:23`
- `audit:mdtests/cpp_virtual_method_interface.md:37:5`
- `audit:mdtests/cpp_virtual_override_renames_its_parameters.md:32:5`
- `audit:mdtests/rb_ascent_parent_link_guard.md`
- `lowering:fact-stability differs`
- `mdtest:a_partition_sweep_reaches_a_range_below_its_base.md`
- `mdtest:bubble_sort3_loop_permutation.md`
- `mdtest:joined_pointer_field_store_rejects_overwritten_value.md`
- `mdtest:joined_pointer_field_store_rewrites_model_alias.md`
- `mdtest:rb_ascending_walk_to_root.md`
- `test:clicklang kernel::equality_graph::algebraic_tests::scaling_tests::scalar_conflict_queries_and_selected_merges_skip_ambient_facts`
- `test:clicklang kernel::functions::callback_contract_tests::scaling_tests::checked_transition_projection_ignores_unrelated_caller_frame`
- `test:clicklang kernel::functions::instance_case_selection::scaling_tests::legacy_checked_fold_requirements_ignore_unrelated_stated_facts`
- `test:clicklang kernel::primitives::memory_equality_index::cell_tests::scaling_tests::ordered_symbolic_subrange_selects_its_retained_residual_without_scanning`
- `test:clicklang kernel::proof::execution::tests::scaling_tests::interface_aliased_wide_read_preserves_scope_history_and_scales`
- `test:clicklang kernel::proof::obligations::outcome_claim_goal_tests::scaling_tests::ordinary_closing_steps_ignore_unrelated_facts_and_closed_source_claims`
- `test:clicklang kernel::spec::conditional_tests::scaling_tests::bitwise_guard_comparison_work_scales_with_written_source`
- `test:clicklang surface::proof::proof_object::tests::branch_exported_premise_uses_one_selected_anchor_with_logarithmic_work`
- `test:clicklang surface::proof::proof_object::tests::branch_theorem_search_retains_checked_arm_steps_and_scales`
- `test:clicklang surface::proof::proof_object::tests::contextual_store_step_scales_with_unrelated_named_facts`
- `test:clicklang surface::proof::proof_object::tests::execution_unfold_forks_persistently_and_ignores_unrelated_facts`
- `test:clicklang surface::proof::proof_object::tests::fixed_state_apply_search_uses_indexes_and_retains_its_checked_successor`
- `test:clicklang surface::proof::proof_object::tests::fixed_state_instantiate_uses_indexed_universal_and_only_named_guards`
- `test:clicklang surface::proof::proof_object::tests::fixed_state_single_premise_arithmetic_solves_retain_indexed_theorem_steps`
- `test:clicklang surface::proof::proof_object::tests::increment_bound_family_retains_two_indexed_theorem_premises`
- `test:clicklang surface::proof::proof_object::tests::predecessor_solves_retain_indexed_named_rule_premises`
- `test:clicklang surface::proof::proof_object::tests::proof_if_fork_and_join_work_is_logarithmic_in_unrelated_facts`
- `test:clicklang surface::proof::proof_object::tests::scaling_tests::choose_body_indexing_scales_with_selected_body_size`
- `test:clicklang surface::proof::proof_object::tests::surface_structural_solve_retains_recursive_child_proofs_and_scales`
- `test:clicklang surface::proof::proof_object::tests::symbolic_arithmetic_definedness_retains_two_indexed_theorem_premises`
- `test:clicklang surface::tests::authority_conditional_release_tests::authority_parent_entry_alias_expansion_preserves_later_resource_proof`
- `test:clicklang surface::tests::diagnostic_tests::scaling_tests::wide_loop_invariant_bundle_expansion_work_scales_with_members`
- `test:clicklang surface::tests::execution_tests::every_mdtest_names_each_read_once`
- `test:clicklang surface::tests::execution_tests::report_load_variables_in_facts`
- `test:clicklang surface::tests::expansion_tests::a_smart_loop_preserve_phase_tactic_expands_and_reverifies`
- `test:clicklang surface::tests::expansion_tests::bit_field_pointer_and_value_capture_expand_and_replay`
- `test:clicklang surface::tests::expansion_tests::returned_struct_pointer_lemmas_survive_expansion_and_retained_verification`
- `test:clicklang surface::tests::expansion_tests::selected_deferred_closer_freezes_computed_guards_before_parameter_mutation`
- `test:clicklang surface::tests::project_tests::input_cursor_creates_only_canonical_terms`
- `test:clicklang surface::tests::project_tests::owned_segmented_buffer_creates_only_canonical_terms`
- `test:clicklang surface::tests::project_tests::owned_string_creates_only_canonical_terms`
- `test:clicklang surface::tests::project_tests::vector_push_creates_only_canonical_terms`
- `test:clicklang surface::tests::scaling_tests::a_functions_tactic_work_does_not_grow_with_earlier_unrelated_functions`
- `test:clicklang surface::tests::scaling_tests::atomic_retained_evidence_expands_without_unrelated_conditions`
- `test:clicklang surface::tests::scaling_tests::call_requirement_checking_is_linear_in_the_requirement_count`
- `test:clicklang surface::tests::scaling_tests::completed_early_return_contexts_are_reused_for_certification`
- `test:clicklang surface::tests::scaling_tests::composite_borrow_partition_nested_openings_scale_with_depth`
- `test:clicklang surface::tests::scaling_tests::counter_call_chain_ensure_lowering_stays_flat_per_call`
- `test:clicklang surface::tests::scaling_tests::expanded_roundtrip_marginal_and_per_source_byte_work_are_logarithmic`
- `test:clicklang surface::tests::scaling_tests::failing_solve_work_is_flat_along_a_variable_chain`
- `test:clicklang surface::tests::scaling_tests::framed_field_cells_back_edge_closure_follows_its_certificate`
- `test:clicklang surface::tests::scaling_tests::named_unfold_constructs_the_selected_arm_once`
- `test:clicklang surface::tests::scaling_tests::owned_parameter_field_store_work_is_flat`
- `test:clicklang surface::tests::scaling_tests::owned_pointer_parameters_scale_with_their_number`
- `test:clicklang surface::tests::scaling_tests::preserve_body_steps_are_charged_to_themselves_not_to_the_loop`
- `test:clicklang surface::tests::scaling_tests::refuted_constructor_guards_do_not_spell_connected_heap_history`
- `test:clicklang surface::tests::scaling_tests::repeated_retains_of_one_child_scale_with_their_number`
- `test:clicklang surface::tests::scaling_tests::stores_to_chain_ordered_indices_are_quadratic_not_cubic`
- `test:clicklang surface::tests::scaling_tests::symbolic_index_store_work_is_flat_across_recorded_order_chains`
- `test:clicklang surface::tests::scaling_tests::symbolic_read_refold_and_refusal_do_not_enumerate_range_elements`
- `test:clicklang surface::tests::scaling_tests::the_automatic_loop_closer_joins_c_branches_instead_of_walking_every_path`
- `test:clicklang surface::tests::scaling_tests::the_back_edge_without_the_explicit_transport_costs_a_small_multiple`
- `test:clicklang surface::tests::step_shape_scaling_tests::a_partial_borrow_call_ignores_unrelated_owned_objects`
- `test:clicklang surface::tests::step_shape_scaling_tests::later_loop_clauses_ignore_unreferenced_parameters`
- `test:clicklang surface::tests::step_shape_scaling_tests::observing_one_composite_ignores_same_shape_owners`
- `test:clicklang surface::tests::step_shape_scaling_tests::one_write_with_a_borrow_does_not_walk_unrelated_aliases`
- `test:clicklang surface::tests::step_shape_scaling_tests::repeated_writing_calls_ignore_unrelated_folded_owners`
- `test:clicklang surface::tests::surface_syntax::signed_arithmetic_smart_planner_handles_deep_supported_terms_iteratively`
- `test:clicklang surface::tests::tactic_tests::logical_tactics::scaling_tests::extracting_two_call_equalities_ignores_earlier_call_history`
- `test:clicklang::bin/click audit::tests::audits_an_undecided_wide_guard_after_a_recursive_call`
- `test:clicklang::bin/click audit::tests::generic_rust_clause_proofs_stay_on_the_generic_function`
- `test:clicklang::bitcoin_core_money_range upstream_fast_result_fit_down_expands_and_reverifies`
- `test:clicklang::bitcoin_core_money_range upstream_fast_result_fit_down_verifies_beyond_size`
- `test:clicklang::bitcoin_core_money_range upstream_fast_result_fit_up_expands_and_reverifies`
- `test:clicklang::bitcoin_core_money_range upstream_fast_result_fit_up_verifies_beyond_size`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_accepts_native_fee_observer_bounds`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_composes_empty_and_nonempty_result_fit_profiles`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_expands_and_reverifies_offline`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_modular_callers_cover_empty_negative_and_oversize_inputs`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_per_k_expands_and_reverifies_offline`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_per_k_modular_callers_cover_signed_and_oversize_rates`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_per_k_rejects_false_rounding`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_per_k_rejects_inclusive_upper_fit`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_per_k_rejects_missing_authority`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_per_k_rejects_missing_lower_fit`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_per_k_rejects_zero_size`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_per_k_retains_certificates_offline`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_per_k_verifies_unchanged_down_rounding`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_rejects_false_empty_result`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_rejects_false_minimum_correction`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_rejects_inclusive_lower_fit`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_rejects_missing_amount_guard`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_rejects_missing_fee_authority`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_rejects_missing_lower_fit`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_rejects_missing_size_authority`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_rejects_missing_size_guard`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_rejects_missing_upper_fit`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_rejects_stale_reachable_header_offline`
- `test:clicklang::bitcoin_core_money_range upstream_getfee_retains_certificates_offline`
- `test:clicklang::bitcoin_core_money_range upstream_symbolic_fast_fee_evaluation_down_expands_and_reverifies`
- `test:clicklang::bitcoin_core_money_range upstream_symbolic_fast_fee_evaluation_down_has_exact_floor_bounds`
- `test:clicklang::bitcoin_core_money_range upstream_symbolic_fast_fee_evaluation_up_expands_and_reverifies`
- `test:clicklang::bitcoin_core_money_range upstream_symbolic_fast_fee_evaluation_up_has_exact_ceiling_bounds`
- `test:clicklang::bitcoin_core_money_range upstream_unified_fee_evaluation_down_expands_and_reverifies`
- `test:clicklang::bitcoin_core_money_range upstream_unified_fee_evaluation_down_rejects_false_rounding_and_missing_transport`
- `test:clicklang::bitcoin_core_money_range upstream_unified_fee_evaluation_down_verifies_all_fee_branches`
- `test:clicklang::bitcoin_core_money_range upstream_unified_fee_evaluation_up_expands_and_reverifies`
- `test:clicklang::bitcoin_core_money_range upstream_unified_fee_evaluation_up_rejects_false_rounding_and_missing_transport`
- `test:clicklang::bitcoin_core_money_range upstream_unified_fee_evaluation_up_verifies_all_fee_branches`
- `test:clicklang::bitcoin_core_money_range upstream_unified_result_fit_down_checks_native_fee_bounds_and_branch_transport`
- `test:clicklang::bitcoin_core_money_range upstream_unified_result_fit_down_expands_and_reverifies`
- `test:clicklang::bitcoin_core_money_range upstream_unified_result_fit_down_verifies_all_fee_branches_beyond_size`
- `test:clicklang::bitcoin_core_money_range upstream_unified_result_fit_up_checks_native_fee_bounds_and_branch_transport`
- `test:clicklang::bitcoin_core_money_range upstream_unified_result_fit_up_expands_and_reverifies`
- `test:clicklang::bitcoin_core_money_range upstream_unified_result_fit_up_verifies_all_fee_branches_beyond_size`
- `test:clicklang::compiler_import pinned_zlib_repeated_blocks_match_checked_shared_specification_offline`
- `test:clicklang::cpp_import construction_assignment_saved_reference_offset_read_offline`
- `test:clicklang::cpp_import cpp_const_pointer_constructed_view_getter_composes`
- `test:clicklang::cpp_import cpp_external_backing_reference_survives_descriptor_destruction_offline`
- `test:clicklang::examples frozen_mutex_composition_verifies`
- `test:clicklang::examples frozen_shared_heap_lifecycles_verify`
- `test:clicklang::examples rbtree_erase_color_flips_red_all_requires_left_detached_child_link`
- `test:clicklang::examples rbtree_erase_color_flips_red_all_requires_left_inner_parent_link`
- `test:clicklang::examples rbtree_erase_color_general_flips_outer_left_requires_parent_child_link`
- `test:clicklang::examples rbtree_erase_color_general_flips_outer_requires_far_child_blackening`
- `test:clicklang::examples rbtree_erase_color_general_flips_outer_requires_near_parent`
- `test:clicklang::examples rbtree_erase_color_general_flips_red_exit_left_requires_parent_link`
- `test:clicklang::examples rbtree_erase_color_general_flips_red_exit_left_requires_sibling_link`
- `test:clicklang::examples rbtree_erase_color_general_flips_red_exit_requires_near_blackening`
- `test:clicklang::examples rbtree_erase_color_general_flips_red_exit_requires_near_parent`
- `test:clicklang::examples rbtree_erase_color_general_flips_red_exit_requires_near_sibling_cursor`
- `test:clicklang::examples rbtree_erase_color_general_flips_red_exit_requires_red_parent`
- `test:clicklang::examples rbtree_erase_color_general_flips_red_exit_right_requires_parent_link`
- `test:clicklang::examples rbtree_erase_color_general_flips_red_exit_right_requires_sibling_link`
- `test:clicklang::examples rbtree_erase_color_general_flips_rotations_requires_inner_node_as_sibling`
- `test:clicklang::examples rbtree_erase_color_general_flips_rotations_requires_old_sibling_as_far_child`
- `test:clicklang::examples rbtree_erase_color_general_inner_left_requires_attached_old_sibling`
- `test:clicklang::examples rbtree_erase_color_general_inner_left_requires_detached_inner_child`
- `test:clicklang::examples rbtree_erase_color_general_inner_left_requires_old_sibling_parent`
- `test:clicklang::examples rbtree_erase_color_general_outer_left_requires_parent_blackening`
- `test:clicklang::examples rbtree_erase_color_general_outer_left_requires_sibling_child_link`
- `test:clicklang::examples rbtree_erase_color_general_outer_nonempty_left_requires_near_link`
- `test:clicklang::examples rbtree_erase_color_general_outer_right_requires_sibling_child_link`
- `test:clicklang::examples rbtree_erase_color_general_red_sibling_left_requires_sibling_link`
- `test:clicklang::examples rbtree_erase_color_general_red_sibling_outer_left_requires_second_parent_link`
- `test:clicklang::examples rbtree_erase_color_general_red_sibling_right_requires_sibling_link`
- `test:clicklang::examples rbtree_erase_left_child_requires_blackening`
- `test:clicklang::libcxx_functional libcxx_std_function_holds_a_capturing_lambda`
- `test:clicklang::rust_import adler2_helpers::adler32_prepared_demonstration_verifies_offline`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_general_compute_proves_original_body`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_general_compute_tools_recheck_original_contract`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_general_partition_and_outer_progress_verify`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_general_partition_rejects_stale_and_truncated_metadata`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_general_public_checksum_matches_common_spec`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_general_public_checksum_tools_check_all_original_bodies`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_incremental_client_live_refresh_checks_the_input_closure`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_incremental_client_matches_concatenated_input`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_incremental_client_tools_check_all_original_bodies`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_resumed_client_live_refresh_checks_the_input_closure`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_resumed_client_matches_concatenated_input_and_rejects_false_claims`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_resumed_client_tools_check_all_original_bodies`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_scalar_tail_bounds_verify`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_scalar_tail_bounds_verify_expand_and_reject_false_updates`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_proves_original_body`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_rejects_false_final_checksum`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_rejects_false_induction_and_final_bounds`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_rejects_false_recombined_prefix_a`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_rejects_false_recombined_prefix_b`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_rejects_false_tail_state_and_ranking`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_rejects_false_vector_prefix_a`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_rejects_false_vector_prefix_b`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_rejects_missing_view_and_full_outer_batch`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_rejects_stale_scalar_a`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_rejects_wrong_constructor_input_positions`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_rejects_wrong_scalar_byte`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_requires_canonical_a`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_requires_canonical_b`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_tools_recheck_original_contract`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_three_byte_compute_tools_recheck_original_contract`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_two_byte_compute_tools_recheck_original_contract`
- `test:clicklang::rust_import capturing_closures::charon_capturing_closure_tools_recheck_expanded_certificates`
- `test:clicklang::rust_import capturing_closures::charon_capturing_closures_meet_parameterized_contracts`
- `test:clicklang::rust_import charon_generic_container_verifies_through_a_dyn_container`
- `test:clicklang::rust_import charon_option_values_read_as_click_options`
- `test:clicklang::rust_import charon_result_values_read_as_click_results`
- `test:clicklang::rust_import charon_slice_cli_tools_recheck_expanded_certificates`
- `test:clicklang::rust_import charon_stack_transport_repairs_expand_and_replay`
- `test:clicklang::rust_import impl_fn::charon_impl_fn_arguments_meet_named_contracts`
- `test:clicklang::rust_import impl_fn::charon_impl_fn_tools_recheck_expanded_certificates`
- `test:clicklang::rust_import integer_widths::charon_integer_widths_verify_with_their_panic_checks`
- `test:clicklang::rust_import integer_widths::charon_whole_record_owns_covers_a_64_bit_field_load`
- `test:clicklang::rust_import rust_byte_slice_unsupported_shapes_and_borrow_errors_are_refused`
- `test:clicklang::rust_import rust_enum_claims_are_checked_and_step_names_the_match_split`
- `test:clicklang::rust_import rust_enum_signed_match_arithmetic_verifies`
- `test:clicklang::rust_import rust_fixed_array_unsupported_shapes_and_conflicting_borrows_are_refused`
- `test:clicklang::rust_import rust_while_loop_rejects_unsupported_control_flow_and_guards`
- `test:clicklang::rust_import trait_objects::charon_trait_objects_tools_recheck_expanded_certificates`

## Slowest checks

| Check | Time |
|---|---|
| `example:rbtree/rbtree-augmented` | 166.1s |
| `example:rbtree/rbtree-erase` | 140.8s |
| `example:arena` | 93.8s |
| `example:rbtree/rbtree-insert` | 68.6s |
| `example:rbtree/rbtree-model` | 58.5s |
| `example:bounded-pool` | 44.8s |
| `example:string-get-size` | 34.4s |
| `example:owned-vector` | 30.4s |
| `example:multifile-registry` | 18.7s |
| `example:owned-string` | 10.8s |
| `example:input-cursor` | 8.9s |
| `example:rust-iterators` | 7.7s |
| `example:rust-iter-references` | 7.2s |
| `example:cpp-stack` | 6.1s |
| `example:owned-split-buffer` | 6.0s |

