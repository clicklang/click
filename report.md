# Nightly 2026-12-28 at 11bbb1953ea1

Run: https://github.com/clicklang/click/actions/runs/52337038812
**5 failing**: 4 new, 1 persisting; 152 fixed since d5098900f292

| Job or phase | Result | Time |
|---|---|---|
| job `slow-tests` | failure | |
| job `expansion-audit` | failure | |
| job `raise-lower-audit` | success | |
| job `fact-stability-audit` | success | |
| job `integrations` | success | |
| `expansion` | exit 1 | 28m52s |
| `fact-stability` | passed | 2m55s |
| `raise-lower` | passed | 3m59s |
| `clippy` | passed | 3m07s |
| `tests-1/3` | exit 100 | 34m22s |
| `fixtures` | exit 100 | 3m48s |
| `tests-2/3` | passed | 33m23s |
| `tests-3/3` | exit 100 | 31m38s |

## New failures

| Check | First line | Reproduce |
|---|---|---|
| audit `examples/rbtree/rbtree-augmented/rbtree_size_insert_mirrored_double_rotation.click` | could not lower resource `sized_at` argument 0: missing pure fact | `cargo run --release --bin click -- audit examples/rbtree/rbtree-augmented/rbtree_size_insert_mirrored_double_rotation.click` |
| example `rbtree/rbtree-augmented` | sidecar `examples/rbtree/rbtree-augmented/rbtree_size_insert_mirrored_double_rotation.click` failed: could not lower resource `sized_at` argument 0: missing pure fact | `RUST_MIN_STACK=8388608 CLICK_EXAMPLE=rbtree/rbtree-augmented cargo test --test examples -- --exact example_projects` |
| test `click-verifier surface::proof::proof_object::tests::contextual_store_step_scales_with_unrelated_named_facts` | missing resource registration at memory input admission | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::proof::proof_object::tests::contextual_store_step_scales_with_unrelated_named_facts)'` |
| test `clicklang::bin/click tests::documented_entry_restrictions_report_contract_errors` | mutex_helper_transfers_rejects_missing_state.md: tactic error: `mutex_helper_transfers_rejects_missing_state.md:23:3 (in release)` tactic 0 | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --bin click -E 'test(=tests::documented_entry_restrictions_report_contract_errors)'` |

## Persisting failures

| Check | First line | Reproduce |
|---|---|---|
| test `clicklang::examples rbtree_sized_mirrored_double_rotation_retained_session_expansion_rechecks` | the expanded rotation must recheck against the retained function environment: could not lower resource `sized_at` argument 0: missing pure fact | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test examples -E 'test(=rbtree_sized_mirrored_double_rotation_retained_session_expansion_rechecks)'` |

## Fixed since the previous night

- `audit:examples/arena/arena_cells.click`
- `audit:examples/detachable-buffer/detachable_buffer.click:62:5`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_change_child.click:67:68`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_color_flip.click:95:92`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_context_color_flip.click:145:107`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_context_double_far_rotation.click:142:141`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_context_double_middle_subtree_rotation.click:150:200`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_context_double_rotation.click:123:121`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_context_focus_rotation.click:124:144`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_context_middle_rotation.click:115:149`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_context_middle_subtree_rotation.click:115:195`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_context_rotation.click:121:119`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_context_stop.click:49:46`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_context_uncle_rotation.click:115:210`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_double_rotation.click:83:99`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_flip_boundary.click:83:46`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_flip_chain.click:113:46`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_mirrored_color_flip.click:94:94`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_mirrored_context_color_flip.click:144:109`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_mirrored_context_double_far_rotation.click:137:143`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_mirrored_context_double_middle_subtree_rotation.click:144:202`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_mirrored_context_double_rotation.click:118:123`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_mirrored_context_focus_rotation.click:119:146`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_mirrored_context_rotation.click:116:121`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_mirrored_context_uncle_rotation.click:114:212`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_mirrored_double_rotation.click:83:101`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_mirrored_rotation.click:75:93`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_rotation.click:79:82`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_rotate_model.click:1123:49`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_rotate_model.click:74:49`
- `audit:examples/rbtree/rbtree-erase/rbtree_change_child.click:240:53`
- `audit:examples/rbtree/rbtree-erase/rbtree_erase_augmented.click:164:79`
- `audit:examples/rbtree/rbtree-erase/rbtree_erase_augmented.click:567:36`
- `audit:examples/rbtree/rbtree-erase/rbtree_erase_color_flips_red_all.click`
- `audit:examples/rbtree/rbtree-erase/rbtree_rotate_set_parents.click:18:22`
- `audit:examples/rbtree/rbtree-insert/rbtree_insert.click`
- `audit:examples/rbtree/rbtree-insert/rbtree_insert_rotation.click:58:13`
- `audit:examples/string-get-size/string_get_size.click`
- `audit:mdtests/a_call_given_abstract_owners_keeps_a_cell_of_a_range.md:78:1`
- `audit:mdtests/a_call_that_locks_and_produces_keeps_what_it_promises.md:95:5`
- `audit:mdtests/a_lent_resource_that_keeps_its_fields_but_moves_has_the_value_the_call_gives.md:43:5`
- `audit:mdtests/a_local_a_worker_wrote_keeps_its_resource_facts.md:78:13`
- `audit:mdtests/a_loop_calls_with_an_abstract_owner_beside_a_view.md:66:5`
- `audit:mdtests/a_loop_calls_with_an_abstract_owner_beside_a_view.md:81:5`
- `audit:mdtests/a_rotation_callbacks_view_needs_no_stated_boundary.md:145:33`
- `audit:mdtests/an_element_read_before_a_call_is_read_again_after_it.md:26:1`
- `audit:mdtests/an_integer_stated_body_fact_assembles_a_c_string_view.md:43:5`
- `audit:mdtests/arena_prefix_free_reads_region_arena.md:83:5`
- `audit:mdtests/cpp_class_object_state_named_in_a_proof.md:103:13`
- `audit:mdtests/cpp_class_resource_state_lent_as_const.md:67:5`
- `audit:mdtests/cpp_class_subclass_inherits_a_method_it_keeps.md:72:1`
- `audit:mdtests/cpp_class_template_object_state.md:80:5`
- `audit:mdtests/cpp_generic_class_state_in_a_resource.md:176:13`
- `audit:mdtests/do_while_restored_field_frame_remains_separate.md:60:23`
- `audit:mdtests/do_while_restored_frame_remains_separate.md:60:23`
- `audit:mdtests/entry_alignment_premise_expands.md:165:13`
- `audit:mdtests/joined_pointer_field_store_rewrites_model_alias.md`
- `audit:mdtests/owned_range_fact_across_a_preserved_pointer_call.md:42:5`
- `audit:mdtests/owned_range_fact_direct_base_rejoins.md:27:5`
- `audit:mdtests/rb_next.md:1705:28`
- `audit:mdtests/rb_prev.md:1700:28`
- `audit:mdtests/rb_replace_node.md:261:5`
- `audit:mdtests/resource_field_memory_endpoint.md:78:5`
- `audit:mdtests/resource_unfold_binds_scalar_field.md:67:23`
- `audit:mdtests/resource_unfold_reads_the_opened_field.md:51:23`
- `example:arena`
- `example:rbtree/rbtree-erase`
- `example:rbtree/rbtree-insert`
- `example:string-get-size`
- `integration:cjson`
- `lowering:fact-stability differs`
- `mdtest:branch_interface_rejects_changed_aliased_wide_word.md`
- `mdtest:joined_pointer_field_read_rejects_different_field.md`
- `mdtest:joined_pointer_field_store_rewrites_model_alias.md`
- `test:click-kernel kernel::borrows::tests::scaling_tests::overlapping_memory_view_clustering_handles_chains_and_equal_starts`
- `test:click-kernel kernel::functions::callback_contract_tests::scaling_tests::checked_transition_projection_ignores_unrelated_caller_frame`
- `test:click-kernel kernel::functions::mixed_return_resources::scaling_tests::composite_parameter_footprints_scale_with_parts_not_the_frame_or_alias_classes`
- `test:click-kernel kernel::primitives::memory_equality_index::cell_tests::scaling_tests::captured_interior_pointer_reads_keep_owned_bounds_and_opaque_base_identity`
- `test:click-kernel kernel::primitives::memory_equality_index::cell_tests::scaling_tests::checked_attachment_is_flat_beside_unrelated_equality_history`
- `test:click-kernel kernel::primitives::memory_equality_index::cell_tests::scaling_tests::first_memory_occurrence_on_a_sibling_uses_closed_equality_state`
- `test:click-kernel kernel::primitives::memory_equality_index::projection_tests::scaling_tests::fresh_and_framing_publication_do_not_scan_ambient_inputs`
- `test:click-kernel kernel::tests::resource_tests::scaling_tests::narrow_ownership_query_scales_with_selected_pieces`
- `test:click-kernel kernel::tests::resource_tests::scaling_tests::native_ownership_query_scales_with_selected_pieces`
- `test:click-verifier program_tests::linux_rbtree::linux_rbtree_locked_contracts_verify_offline`
- `test:click-verifier surface::tests::expansion_tests::an_unfold_bound_scalar_field_expands_and_reverifies`
- `test:click-verifier surface::tests::expansion_tests::cpp_allocation_rewrites_expand_and_replay`
- `test:click-verifier surface::tests::expansion_tests::opened_field_replays_with_ordinary_preservation`
- `test:click-verifier surface::tests::expansion_tests::original_arena_alloc_expands_without_transport_and_rechecks`
- `test:click-verifier surface::tests::expansion_tests::original_arena_init_expands_without_transport_and_rechecks`
- `test:click-verifier surface::tests::expansion_tests::original_arena_pipeline_return_expands_without_transport_and_rechecks`
- `test:click-verifier surface::tests::expansion_tests::original_arena_write_expands_without_transport_and_rechecks`
- `test:click-verifier surface::tests::expansion_tests::returned_struct_pointer_lemmas_survive_expansion_and_retained_verification`
- `test:click-verifier surface::tests::expansion_tests::saved_memory_descriptors_expand_and_replay`
- `test:click-verifier surface::tests::expansion_tests::store_ownership_frame_repairs_expand_without_search`
- `test:click-verifier surface::tests::preservation::pointer_rejection_prefixes_expand_and_replay`
- `test:click-verifier surface::tests::preservation::resource_scope_preservation_migrations_expand_and_replay`
- `test:click-verifier surface::tests::scaling_tests::owned_parameter_field_store_work_is_flat`
- `test:click-verifier surface::tests::step_shape_scaling_tests::pointer_field_links_cost_the_same_at_every_position`
- `test:clicklang::bin/click audit::tests::an_unfold_bound_scalar_field_audits_every_site`
- `test:clicklang::bin/click expand::tests::a_large_certificate_expands_within_separate_phase_budgets`
- `test:clicklang::bitcoin_core_money_range pinned_spanreader_read32_verifies_and_replays_both_outcomes_offline`
- `test:clicklang::documentation local_markdown_links_resolve`
- `test:clicklang::examples cell_source_repair_arena_replays`
- `test:clicklang::examples pointer_history_repair_arena_replays`
- `test:clicklang::examples rbtree_erase_color_flips_red_all_requires_left_detached_child_link`
- `test:clicklang::examples rbtree_erase_color_flips_red_all_requires_left_inner_parent_link`
- `test:clicklang::examples rbtree_erase_color_general_flips_outer_left_requires_parent_child_link`
- `test:clicklang::examples rbtree_erase_color_general_flips_outer_requires_far_child_blackening`
- `test:clicklang::examples rbtree_erase_color_general_flips_outer_requires_near_parent`
- `test:clicklang::examples rbtree_erase_color_general_flips_outer_right_requires_parent_child_link`
- `test:clicklang::examples rbtree_erase_color_general_flips_red_exit_left_requires_parent_link`
- `test:clicklang::examples rbtree_erase_color_general_flips_red_exit_left_requires_sibling_link`
- `test:clicklang::examples rbtree_erase_color_general_flips_red_exit_requires_near_blackening`
- `test:clicklang::examples rbtree_erase_color_general_flips_red_exit_requires_near_parent`
- `test:clicklang::examples rbtree_erase_color_general_flips_red_exit_requires_near_sibling_cursor`
- `test:clicklang::examples rbtree_erase_color_general_flips_red_exit_requires_red_parent`
- `test:clicklang::examples rbtree_erase_color_general_flips_red_exit_right_requires_parent_link`
- `test:clicklang::examples rbtree_erase_color_general_flips_red_exit_right_requires_sibling_link`
- `test:clicklang::examples rbtree_erase_color_general_flips_requires_focus_ascent`
- `test:clicklang::examples rbtree_erase_color_general_flips_rotations_requires_first_grandchild_blackening`
- `test:clicklang::examples rbtree_erase_color_general_flips_rotations_requires_first_grandchild_parent`
- `test:clicklang::examples rbtree_erase_color_general_flips_rotations_requires_inner_node_as_sibling`
- `test:clicklang::examples rbtree_erase_color_general_flips_rotations_requires_old_sibling_as_far_child`
- `test:clicklang::examples rbtree_erase_color_general_flips_rotations_right_requires_inner_child_link`
- `test:clicklang::examples rbtree_erase_color_general_flips_rotations_right_requires_sibling_child_link`
- `test:clicklang::examples rbtree_erase_color_general_inner_left_requires_attached_old_sibling`
- `test:clicklang::examples rbtree_erase_color_general_inner_left_requires_detached_inner_child`
- `test:clicklang::examples rbtree_erase_color_general_inner_left_requires_old_sibling_parent`
- `test:clicklang::examples rbtree_erase_color_general_inner_right_requires_attached_old_sibling`
- `test:clicklang::examples rbtree_erase_color_general_inner_right_requires_detached_inner_child`
- `test:clicklang::examples rbtree_erase_color_general_outer_left_requires_parent_blackening`
- `test:clicklang::examples rbtree_erase_color_general_outer_left_requires_sibling_child_link`
- `test:clicklang::examples rbtree_erase_color_general_outer_nonempty_left_requires_near_link`
- `test:clicklang::examples rbtree_erase_color_general_outer_nonempty_right_requires_near_link`
- `test:clicklang::examples rbtree_erase_color_general_outer_right_requires_sibling_child_link`
- `test:clicklang::examples rbtree_erase_color_general_red_left_requires_parent_blackening`
- `test:clicklang::examples rbtree_erase_color_general_red_left_requires_sibling_recoloring`
- `test:clicklang::examples rbtree_erase_color_general_red_left_requires_the_sibling_parent`
- `test:clicklang::examples rbtree_erase_color_general_red_sibling_left_requires_sibling_link`
- `test:clicklang::examples rbtree_erase_color_general_red_sibling_outer_left_requires_second_parent_link`
- `test:clicklang::examples rbtree_erase_color_general_red_sibling_outer_right_requires_second_parent_link`
- `test:clicklang::examples rbtree_erase_color_general_red_sibling_right_requires_sibling_link`
- `test:clicklang::examples rbtree_erase_color_general_root_left_requires_the_null_parent_cursor`
- `test:clicklang::examples rbtree_insert_whole_claim_expansion_verifies`
- `test:clicklang::examples rbtree_sized_context_double_rotation_retained_session_expansion_rechecks`
- `test:clicklang::examples rbtree_sized_context_rotation_retained_session_expansion_rechecks`
- `test:clicklang::examples rbtree_sized_mirrored_context_double_rotation_retained_session_expansion_rechecks`
- `test:clicklang::examples rbtree_sized_mirrored_context_rotation_retained_session_expansion_rechecks`
- `test:clicklang::examples rbtree_sized_uncle_rotation_origin_order_and_expansion_recheck`
- `test:clicklang::examples rbtree_solve_recolor_expansion_rechecks`
- `test:clicklang::examples separation_history_repairs_expand_and_replay`
- `test:clicklang::examples written_store_alias_frame_expands_and_rechecks`

## Lowering audits

Fact-stability `differs` and `paths` fail the night; the raise/lower counts are tracked, and a rise in any outcome but `same` is flagged.

| Audit | Outcome | Tonight | Previous | Change |
|---|---|---|---|---|
| fact-stability | `failing` | 0 | 1 | -1 |
| fact-stability | `checked` | 1013067 | 968674 | +44393 |
| fact-stability | `tracked` | 242 | 242 | +0 |
| fact-stability | `unexpected` | 1 | 5 | -4 |
| fact-stability | `read-resolved` | 1 | 1 | +0 |
| fact-stability | `refused` | 242 | 242 | +0 |
| raise-lower | `failing` | 115 | 162 | -47 |
| raise-lower | `checked` | 195180 | 185988 | +9192 |
| raise-lower | `tracked` | 0 | 0 | +0 |
| raise-lower | `unexpected` | 1 | 5 | -4 |
| raise-lower | `differs` | 84 | 88 | -4 |
| raise-lower | `same` | 195085 | 185836 | +9249 |
| raise-lower | `unlowered` | 7 | 7 | +0 |
| raise-lower | `unraised` | 24 | 67 | -43 |

## Audits

- fact-stability: **0 failing** of 1013067 checked (-1 since the previous night); 242 tracked; 1 containers did not verify as expected
- raise-lower: **115 failing** of 195180 checked (-47 since the previous night); 0 tracked; 1 containers did not verify as expected

Every failure, with its first night and the command that reproduces it, is in `failures.tsv` beside this report (`git show FETCH_HEAD:failures.tsv`).

### New tonight

| Id | Audit | Outcome | Kind | Container | Claim or site | Fact | Reproduce |
|---|---|---|---|---|---|---|---|
| `30cacac8f8c5` | raise-lower | `differs` | `ResourceSeparate` | `mdtests/a_store_in_an_open_body_can_reach_what_stood_beside_the_resource.md` | `a_store_in_an_open_body_can_reach_what_stood_beside_the_resource.md:26:3` | `separate(vec(n, d), memory(slot[0]))` | `click audit raise-lower --claim a_store_in_an_open_body_can_reach_what_stood_beside_the_resource.md:26:3 mdtests/a_store_in_an_open_body_can_reach_what_stood_beside_the_resource.md` |
| `46ab7c417e4b` | raise-lower | `differs` | `ResourceContains` | `mdtests/a_resource_does_not_contain_a_part_it_no_longer_points_at.md` | `a_resource_does_not_contain_a_part_it_no_longer_points_at.md:22:3` | `contains(top(h), buf(old(h[0])))` | `click audit raise-lower --claim a_resource_does_not_contain_a_part_it_no_longer_points_at.md:22:3 mdtests/a_resource_does_not_contain_a_part_it_no_longer_points_at.md` |
| `4d824c1adf01` | raise-lower | `differs` | `ResourceSeparate` | `mdtests/a_separation_does_not_outlive_a_write_in_an_open_resource.md` | `a_separation_does_not_outlive_a_write_in_an_open_resource.md:41:3` | `separate(vec(n, d), memory(slot[0]))` | `click audit raise-lower --claim a_separation_does_not_outlive_a_write_in_an_open_resource.md:41:3 mdtests/a_separation_does_not_outlive_a_write_in_an_open_resource.md` |
| `4e29a2ff8cc1` | raise-lower | `differs` | `ResourceSeparate` | `mdtests/a_separation_does_not_hold_in_an_open_resource_a_loop_writes.md` | `a_separation_does_not_hold_in_an_open_resource_a_loop_writes.md:32:3` | `separate(vec(n, d), memory(slot[0]))` | `click audit raise-lower --claim a_separation_does_not_hold_in_an_open_resource_a_loop_writes.md:32:3 mdtests/a_separation_does_not_hold_in_an_open_resource_a_loop_writes.md` |
| `86eecdf1cffa` | raise-lower | `differs` | `ResourceContains` | `mdtests/break_after_a_call_keeps_memory_owned_under_an_equal_name.md` | `break_after_a_call_keeps_memory_owned_under_an_equal_name.md:26:3` | `contains(memory(q[1]), region(1).footprint)` | `click audit raise-lower --claim break_after_a_call_keeps_memory_owned_under_an_equal_name.md:26:3 mdtests/break_after_a_call_keeps_memory_owned_under_an_equal_name.md` |
| `87cbd8c611ce` | raise-lower | `differs` | `ResourceSeparate` | `mdtests/a_grown_resource_is_not_separate_from_the_cell_it_took_in.md` | `a_grown_resource_is_not_separate_from_the_cell_it_took_in.md:25:3` | `separate(buffer(p), memory(a[2]))` | `click audit raise-lower --claim a_grown_resource_is_not_separate_from_the_cell_it_took_in.md:25:3 mdtests/a_grown_resource_is_not_separate_from_the_cell_it_took_in.md` |
| `ba1a6641867f` | expansion | `failed` | `site` | `examples/rbtree/rbtree-augmented/rbtree_size_insert_mirrored_double_rotation.click` | `examples/rbtree/rbtree-augmented/rbtree_size_insert_mirrored_double_rotation.click` | `could not lower resource `sized_at` argument 0: missing pure fact` | `cargo run --release --bin click -- audit examples/rbtree/rbtree-augmented/rbtree_size_insert_mirrored_double_rotation.click` |
| `c7ff99075fb1` | raise-lower | `differs` | `ResourceSeparate` | `mdtests/cpp_a_separation_does_not_outlive_a_write_in_an_open_resource.md` | `cpp_a_separation_does_not_outlive_a_write_in_an_open_resource.md:21:3` | `separate(vec(n, d), memory(slot[0]))` | `click audit raise-lower --claim cpp_a_separation_does_not_outlive_a_write_in_an_open_resource.md:21:3 mdtests/cpp_a_separation_does_not_outlive_a_write_in_an_open_resource.md` |
| `c974f23c41c0` | raise-lower | `differs` | `ResourceSeparate` | `mdtests/cpp_a_separation_does_not_outlive_a_write_in_an_open_resource.md` | `cpp_a_separation_does_not_outlive_a_write_in_an_open_resource.md:21:3` | `separate(vec(n, d), memory(slot[0..*n]))` | `click audit raise-lower --claim cpp_a_separation_does_not_outlive_a_write_in_an_open_resource.md:21:3 mdtests/cpp_a_separation_does_not_outlive_a_write_in_an_open_resource.md` |
| `dfad47426c11` | raise-lower | `differs` | `ResourceSeparate` | `mdtests/a_separation_does_not_outlive_a_write_to_an_open_local.md` | `a_separation_does_not_outlive_a_write_to_an_open_local.md:29:3` | `separate(vec(p, d), memory(slot[0]))` | `click audit raise-lower --claim a_separation_does_not_outlive_a_write_to_an_open_local.md:29:3 mdtests/a_separation_does_not_outlive_a_write_to_an_open_local.md` |
| `e3ada7ed6ac2` | raise-lower | `differs` | `ResourceSeparate` | `mdtests/a_store_in_an_open_body_can_reach_what_stood_beside_the_resource.md` | `a_store_in_an_open_body_can_reach_what_stood_beside_the_resource.md:26:3` | `separate(vec(n, d), memory(slot[0..*n]))` | `click audit raise-lower --claim a_store_in_an_open_body_can_reach_what_stood_beside_the_resource.md:26:3 mdtests/a_store_in_an_open_body_can_reach_what_stood_beside_the_resource.md` |
| `e8330c8188bd` | raise-lower | `differs` | `ResourceSeparate` | `mdtests/a_separation_does_not_hold_in_an_open_resource_a_loop_writes.md` | `a_separation_does_not_hold_in_an_open_resource_a_loop_writes.md:32:3` | `separate(vec(n, d), memory(slot[0..*n]))` | `click audit raise-lower --claim a_separation_does_not_hold_in_an_open_resource_a_loop_writes.md:32:3 mdtests/a_separation_does_not_hold_in_an_open_resource_a_loop_writes.md` |
| `e9955600ce9a` | raise-lower | `differs` | `ResourceSeparate` | `mdtests/a_separation_does_not_outlive_a_write_in_an_open_resource.md` | `a_separation_does_not_outlive_a_write_in_an_open_resource.md:41:3` | `separate(vec(n, d), memory(slot[0..*n]))` | `click audit raise-lower --claim a_separation_does_not_outlive_a_write_in_an_open_resource.md:41:3 mdtests/a_separation_does_not_outlive_a_write_in_an_open_resource.md` |

### By shape

| Audit | Outcome | Kind | Failures | New | Example | Reproduce the example |
|---|---|---|---|---|---|---|
| raise-lower | `differs` | `ResourceContains` | 20 | 2 | `mdtests/a_call_writing_calloc_memory_through_a_returned_pointer_ends_its_zeros.md`: `contains(memory(q[1]), region(8).footprint)` | `click audit raise-lower --claim a_call_writing_calloc_memory_through_a_returned_pointer_ends_its_zeros.md:37:5 mdtests/a_call_writing_calloc_memory_through_a_returned_pointer_ends_its_zeros.md` |
| raise-lower | `differs` | `ResourceSeparate` | 11 | 10 | `mdtests/a_grown_resource_is_not_separate_from_the_cell_it_took_in.md`: `separate(buffer(p), memory(a[2]))` | `click audit raise-lower --claim a_grown_resource_is_not_separate_from_the_cell_it_took_in.md:25:3 mdtests/a_grown_resource_is_not_separate_from_the_cell_it_took_in.md` |
| raise-lower | `differs` | `predicate:internal` | 11 | 0 | `mdtests/a_pointer_distance_at_byte_offsets_must_fit.md`: `defined(&p[k] - &p[10446744073709551616u64])` | `click audit raise-lower --claim a_pointer_distance_at_byte_offsets_must_fit.md:12:5 mdtests/a_pointer_distance_at_byte_offsets_must_fit.md` |
| raise-lower | `differs` | `condition:Compare(int32 ==)` | 9 | 0 | `mdtests/a_call_reads_a_written_range_at_an_offset.md`: `statement(0).call(at, 0).result == old(*(q[(a + 5)])) as int32` | `click audit raise-lower --claim a_call_reads_a_written_range_at_an_offset.md:24:1 mdtests/a_call_reads_a_written_range_at_an_offset.md` |
| raise-lower | `differs` | `condition:PointerEqual` | 7 | 0 | `mdtests/a_loop_call_advances_a_local_pointer_through_its_address.md`: `(c[(i + 1)]) == (c[(i + 1u64)])` | `click audit raise-lower --claim a_loop_call_advances_a_local_pointer_through_its_address.md:46:3 mdtests/a_loop_call_advances_a_local_pointer_through_its_address.md` |
| raise-lower | `differs` | `condition:AddressEqual` | 6 | 0 | `mdtests/a_fold_may_hide_the_address_of_an_unaddressed_local.md`: `&i != 0` | `click audit raise-lower --claim a_fold_may_hide_the_address_of_an_unaddressed_local.md:28:3 mdtests/a_fold_may_hide_the_address_of_an_unaddressed_local.md` |
| raise-lower | `unraised` | `condition:Compare(int32 ==)` | 6 | 0 | `mdtests/a_first_statement_passes_the_address_of_a_parameter.md`: `k == 5` | `click audit raise-lower --claim a_first_statement_passes_the_address_of_a_parameter.md:59:5 mdtests/a_first_statement_passes_the_address_of_a_parameter.md` |
| raise-lower | `unraised` | `equal:sequence` | 5 | 0 | `mdtests/a_quantifier_opens_inside_sequences_of_any_element_type.md`: `[flag(w)] ++ [z] == [z, z]` | `click audit raise-lower --claim a_quantifier_opens_inside_sequences_of_any_element_type.md:29:5 mdtests/a_quantifier_opens_inside_sequences_of_any_element_type.md` |
| raise-lower | `differs` | `condition:Compare(uint8 ==)` | 4 | 0 | `mdtests/a_function_using_a_slices_length_changes_with_the_bytes.md`: `old(last(slice::from_raw_parts(p, 2u64))) == (if width(slice::from_raw_parts(p, 2u64)) == 2u64 { p[1] } else { 0 })` | `click audit raise-lower --claim a_function_using_a_slices_length_changes_with_the_bytes.md:23:1 mdtests/a_function_using_a_slices_length_changes_with_the_bytes.md` |
| raise-lower | `unraised` | `implies/condition:Float64` | 4 | 0 | `mdtests/promises_a_library_contract_implies_are_accepted.md`: `x < float64_from_bits(0x0000000000000000u64) implies statement(1).call(fabs, 0).result == -x` | `click audit raise-lower --claim promises_a_library_contract_implies_are_accepted.md:33:1 mdtests/promises_a_library_contract_implies_are_accepted.md` |
| raise-lower | `differs` | `and/condition:IntegerLessEqual` | 3 | 0 | `mdtests/a_struct_array_index_does_not_wrap_into_bounds.md`: `to_integer(2305843009213693952u64) * 8 <= 9223372036854775807 and to_integer(2305843009213693952u64) * 8 >= -9223372036854775808` | `click audit raise-lower --claim a_struct_array_index_does_not_wrap_into_bounds.md:21:56 mdtests/a_struct_array_index_does_not_wrap_into_bounds.md` |
| raise-lower | `differs` | `condition:IntegerLessEqual` | 3 | 0 | `mdtests/a_struct_array_index_does_not_wrap_into_bounds.md`: `to_integer(2305843009213693952u64) * 8 <= 9223372036854775807` | `click audit raise-lower --claim a_struct_array_index_does_not_wrap_into_bounds.md:21:56 mdtests/a_struct_array_index_does_not_wrap_into_bounds.md` |
| raise-lower | `unlowered` | `condition:PointerEqual` | 3 | 0 | `mdtests/a_function_of_a_slices_length_or_address_reads_no_bytes.md`: `half(slice::from_raw_parts(p, n)) == slice::from_raw_parts(&p[1], n - 1u64)` | `click audit raise-lower --claim a_function_of_a_slices_length_or_address_reads_no_bytes.md:28:3 mdtests/a_function_of_a_slices_length_or_address_reads_no_bytes.md` |
| raise-lower | `differs` | `condition:Compare(int64 <=)` | 2 | 0 | `mdtests/a_widened_negative_byte_read_as_int64_is_not_its_uint64_value.md`: `-128i64 <= a as uint64 as int64` | `click audit raise-lower --claim a_widened_negative_byte_read_as_int64_is_not_its_uint64_value.md:9:5 mdtests/a_widened_negative_byte_read_as_int64_is_not_its_uint64_value.md` |
| raise-lower | `differs` | `condition:IntegerEqual` | 2 | 0 | `mdtests/a_widened_byte_read_at_the_other_sign_is_an_arithmetic_operand.md`: `to_integer(a as uint64 - 1i64) == -8` | `click audit raise-lower --claim a_widened_byte_read_at_the_other_sign_is_an_arithmetic_operand.md:10:5 mdtests/a_widened_byte_read_at_the_other_sign_is_an_arithmetic_operand.md` |
| raise-lower | `differs` | `condition:IntegerGreaterEqual` | 2 | 0 | `mdtests/a_widened_byte_read_at_the_other_sign_is_an_arithmetic_operand.md`: `to_integer(18446744073709551609u64) - 1 >= -9223372036854775808` | `click audit raise-lower --claim a_widened_byte_read_at_the_other_sign_is_an_arithmetic_operand.md:10:5 mdtests/a_widened_byte_read_at_the_other_sign_is_an_arithmetic_operand.md` |
| raise-lower | `unraised` | `implies/condition:Compare(int32 ==)` | 2 | 0 | `mdtests/a_first_statement_passes_the_address_of_a_parameter.md`: `8u64 == 8u64 implies k == 5` | `click audit raise-lower --claim a_first_statement_passes_the_address_of_a_parameter.md:59:5 mdtests/a_first_statement_passes_the_address_of_a_parameter.md` |
| raise-lower | `unraised` | `implies/condition:PointerEqual` | 2 | 0 | `mdtests/a_quantifier_opens_inside_sequences_of_any_element_type.md`: `[a] == [p] implies a == p` | `click audit raise-lower --claim a_quantifier_opens_inside_sequences_of_any_element_type.md:20:5 mdtests/a_quantifier_opens_inside_sequences_of_any_element_type.md` |
| expansion | `failed` | `site` | 1 | 1 | `examples/rbtree/rbtree-augmented/rbtree_size_insert_mirrored_double_rotation.click`: `could not lower resource `sized_at` argument 0: missing pure fact` | `cargo run --release --bin click -- audit examples/rbtree/rbtree-augmented/rbtree_size_insert_mirrored_double_rotation.click` |
| raise-lower | `differs` | `MemoryLoadable` | 1 | 0 | `mdtests/resource_fact_index_and_range_of_different_signedness.md`: `viewable((p as (uint8 *))[0..(4u32 as uint64 - 0u32 as uint64) * 4u64])` | `click audit raise-lower --claim resource_fact_index_and_range_of_different_signedness.md:31:3 mdtests/resource_fact_index_and_range_of_different_signedness.md` |
| raise-lower | `differs` | `and/condition:Constant` | 1 | 0 | `mdtests/ascii_trim.md`: `true and (0u64 == 0u64 or 0u64 == len or not click::utf8::continuation(old(data[0u64])))` | `click audit raise-lower --claim ascii_trim.md:72:5 mdtests/ascii_trim.md` |
| raise-lower | `differs` | `condition:Compare(int64 ==)` | 1 | 0 | `mdtests/a_value_equal_to_its_own_unsigned_difference_is_decided.md`: `to_integer(c as uint64 - c as uint64 / b) == 1i64` | `click audit raise-lower --claim a_value_equal_to_its_own_unsigned_difference_is_decided.md:19:5 mdtests/a_value_equal_to_its_own_unsigned_difference_is_decided.md` |
| raise-lower | `differs` | `forall/implies/condition:Compare(int32 ==)` | 1 | 0 | `mdtests/an_entry_read_names_the_global_a_local_hides_later.md`: `forall (y: int32) { y == 1 implies old(*p) == 6 }` | `click audit raise-lower --claim an_entry_read_names_the_global_a_local_hides_later.md:31:3 mdtests/an_entry_read_names_the_global_a_local_hides_later.md` |
| raise-lower | `unlowered` | `ResourceSeparate` | 1 | 0 | `mdtests/cpp_a_call_writes_past_the_first_bytes_of_a_generic_value.md`: `separate(memory(v), memory(((char *)&v)[8]))` | `click audit raise-lower --claim cpp_a_call_writes_past_the_first_bytes_of_a_generic_value.md:41:3 mdtests/cpp_a_call_writes_past_the_first_bytes_of_a_generic_value.md` |
| raise-lower | `unlowered` | `and/implies/condition:Compare(int32 ==)` | 1 | 0 | `mdtests/a_proof_may_address_a_local_another_function_shares_the_name_of.md`: `(ok2(old(&i)) implies idp(&i) == 1) and (idp(&i) == 1 implies ok2(old(&i)))` | `click audit raise-lower --claim a_proof_may_address_a_local_another_function_shares_the_name_of.md:41:3 mdtests/a_proof_may_address_a_local_another_function_shares_the_name_of.md` |
| raise-lower | `unlowered` | `condition:Compare(uint8 ==)` | 1 | 0 | `mdtests/cpp_a_generic_store_replaces_a_known_byte_past_its_first_bytes.md`: `at(region(1).exit, v[1]) == 1` | `click audit raise-lower --claim cpp_a_generic_store_replaces_a_known_byte_past_its_first_bytes.md:35:3 mdtests/cpp_a_generic_store_replaces_a_known_byte_past_its_first_bytes.md` |
| raise-lower | `unlowered` | `predicate` | 1 | 0 | `mdtests/a_proof_may_address_a_local_another_function_shares_the_name_of.md`: `ok2(old(&i))` | `click audit raise-lower --claim a_proof_may_address_a_local_another_function_shares_the_name_of.md:41:3 mdtests/a_proof_may_address_a_local_another_function_shares_the_name_of.md` |
| raise-lower | `unraised` | `and/equal:sequence` | 1 | 0 | `mdtests/a_quantifier_opens_inside_sequences_of_any_element_type.md`: `[flag(w)] ++ [z] == [z, z] and w == Tag::Zero` | `click audit raise-lower --claim a_quantifier_opens_inside_sequences_of_any_element_type.md:29:5 mdtests/a_quantifier_opens_inside_sequences_of_any_element_type.md` |
| raise-lower | `unraised` | `condition:Float64` | 1 | 0 | `mdtests/c_float_negation_of_any_float_operand_keeps_signed_zero.md`: `statement(0).call(identity, 0).result == x` | `click audit raise-lower --claim c_float_negation_of_any_float_operand_keeps_signed_zero.md:37:5 mdtests/c_float_negation_of_any_float_operand_keeps_signed_zero.md` |
| raise-lower | `unraised` | `exists/and/equal:sequence` | 1 | 0 | `mdtests/a_quantifier_opens_inside_sequences_of_any_element_type.md`: `exists (t: Tag) { [flag(t)] ++ [z] == [z, z] and t == Tag::Zero }` | `click audit raise-lower --claim a_quantifier_opens_inside_sequences_of_any_element_type.md:29:5 mdtests/a_quantifier_opens_inside_sequences_of_any_element_type.md` |
| raise-lower | `unraised` | `forall/equal:sequence` | 1 | 0 | `mdtests/an_opened_datatype_quantifier_replaces_its_variable_inside_a_sequence.md`: `forall (t: Tag) { [flag(t)] == [z] }` | `click audit raise-lower --claim an_opened_datatype_quantifier_replaces_its_variable_inside_a_sequence.md:16:5 mdtests/an_opened_datatype_quantifier_replaces_its_variable_inside_a_sequence.md` |
| raise-lower | `unraised` | `implies/equal:algebraic` | 1 | 0 | `mdtests/a_quantifier_opens_inside_sequences_of_any_element_type.md`: `[flag(w)] ++ [z] == [z, z] implies w == Tag::Zero` | `click audit raise-lower --claim a_quantifier_opens_inside_sequences_of_any_element_type.md:29:5 mdtests/a_quantifier_opens_inside_sequences_of_any_element_type.md` |

## Slowest checks

| Check | Time |
|---|---|
| `test:click-verifier surface::tests::execution_tests::every_mdtest_names_each_read_once` | 598.6s |
| `test:clicklang::compiler_import pinned_zlib_incremental_c_matches_checked_shared_specification_offline` | 290.2s |
| `test:clicklang::compiler_import pinned_zlib_full_stream_matches_checked_shared_specification_offline` | 255.1s |
| `test:clicklang::compiler_import pinned_zlib_canonical_seed_matches_checked_shared_specification_offline` | 251.9s |
| `test:clicklang::rust_import adler2_helpers::charon_adler2_general_compute_tools_recheck_original_contract` | 216.1s |
| `test:clicklang::compiler_import pinned_zlib_stream_matches_checked_shared_specification_offline` | 213.2s |
| `test:clicklang::compiler_import pinned_zlib_canonical_seed_lemmas_have_checked_bodies` | 166.3s |
| `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_tools_recheck_original_contract` | 161.2s |
| `test:clicklang::rust_import adler2_helpers::adler32_prepared_demonstration_verifies_offline` | 160.4s |
| `test:clicklang::compiler_import pinned_zlib_full_stream_lemmas_have_checked_bodies` | 152.1s |
| `test:clicklang::compiler_import pinned_zlib_seeded_batch_lemmas_have_checked_bodies` | 141.0s |
| `integration:cjson` | 139.0s |
| `test:clicklang::compiler_import pinned_zlib_nmax_batch_matches_checked_shared_specification_offline` | 134.2s |
| `test:clicklang::compiler_import pinned_zlib_repeated_blocks_match_checked_shared_specification_offline` | 125.5s |
| `test:clicklang::rust_import charon_a_mutable_reference_cannot_exchange_the_loan_it_holds` | 113.7s |

