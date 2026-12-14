# Nightly 2026-12-14 at dee6022c4a23

Run: https://github.com/clicklang/click/actions/runs/49165882898
**26 failing**: 8 new, 18 persisting; 3 fixed since e816b68a24ae

**Lowering audits rose:** fact-stability `unexpected` 0 → 6, raise-lower `failing` 0 → 12, raise-lower `unexpected` 0 → 6

| Job or phase | Result | Time |
|---|---|---|
| job `slow-tests` | cancelled | |
| job `expansion-audit` | failure | |
| job `raise-lower-audit` | success | |
| job `fact-stability-audit` | success | |
| job `integrations` | failure | |
| `expansion` | exit 1 | 1h10m |
| `fact-stability` | passed | 8m22s |
| `raise-lower` | passed | 3m49s |
| `clippy` | exit 101 | 4m51s |

## New failures

| Check | First line | Reproduce |
|---|---|---|
| audit `/tmp/click-rust-fixture-81841-0/borrow.click:290:81` | cold replay: `borrow.click:290:81 (in local)` tactic 48: `have` failed for `result == ((((a * 2u32) % 7u32) ^ ((b * 2u32) % 7u32)) as u32)`: `borrow.click:290:81 (in local)` proof step tactic 48 &gt; have body tactic 1: `close()` requires the current goal as an available semantic fact: current goal is… | `cargo run --release --bin click -- audit --claim /tmp/click-rust-fixture-81841-0/borrow.click:290:81 /tmp/click-rust-fixture-81841-0/borrow.click` |
| audit `examples/rbtree/rbtree-augmented/rbtree_size_propagate.click` | `rbtree-augmented/rbtree_size_propagate.click:38:3 (in sized_propagate)` proof step implicit step (implicit tail): `rbtree-augmented/rbtree_size_propagate.click:38:3 (in sized_propagate)` path 0, tactic 1: checked outcome `implicit tail` search did not retain a complete proof for `rbtree-augmented/… | `cargo run --release --bin click -- audit examples/rbtree/rbtree-augmented/rbtree_size_propagate.click` |
| audit `examples/rbtree/rbtree-augmented/rbtree_size_recompute_model.click:58:49` | expansion: `rbtree-augmented/rbtree_size_recompute_model.click:56:5 (in compute_size_restores_subtree_size)` tactic 44: `have` failed for `result == 0 or sized_value(checked.model) == sized_value(old(tree.model))`: `rbtree-augmented/rbtree_size_recompute_model.click:56:5 (in compute_size_restores_s… | `cargo run --release --bin click -- audit --claim examples/rbtree/rbtree-augmented/rbtree_size_recompute_model.click:58:49 examples/rbtree/rbtree-augmented/rbtree_size_recompute_model.click` |
| audit `examples/string-get-size/string_get_size.click` | the verification-session thread stopped during verification-session initialization | `cargo run --release --bin click -- audit examples/string-get-size/string_get_size.click` |
| audit `mdtests/authority_two_control_birth_helpers.md` | Click could not express the requirement for implicit proof search | `cargo run --release --bin click -- audit mdtests/authority_two_control_birth_helpers.md` |
| audit `mdtests/c_decreases_memory_measure_recursion.md` | `c_decreases_memory_measure_recursion.md:36:3 (in drain)` tactic 4: `have` failed for `head(box) &lt; old(head(box))`: `c_decreases_memory_measure_recursion.md:36:3 (in drain)` proof step tactic 4 &gt; have body tactic 2: `close()` failed for `c_decreases_memory_measure_recursion.md:36:3 (in drain)`: cou… | `cargo run --release --bin click -- audit mdtests/c_decreases_memory_measure_recursion.md` |
| audit `mdtests/memcpy_then_terminator_keeps_copied_bytes.md` | `memcpy_then_terminator_keeps_copied_bytes.md:25:3 (in copy_n)` tactic 3: `have` failed for `click::bytes::equal(dst, 0u64, src, 0u64, n)`: `memcpy_then_terminator_keeps_copied_bytes.md:25:3 (in copy_n)` proof step tactic 3 &gt; have body tactic 2 &gt; have body tactic 1 &gt; intro arm tactic 8 &gt; have body … | `cargo run --release --bin click -- audit mdtests/memcpy_then_terminator_keeps_copied_bytes.md` |
| audit `mdtests/memcpy_then_terminator_keeps_copied_unsigned_bytes.md` | `memcpy_then_terminator_keeps_copied_unsigned_bytes.md:28:3 (in copy_u)` tactic 3: `have` failed for `click::bytes::equal(dst, 0u64, src, 0u64, 4u64)`: `memcpy_then_terminator_keeps_copied_unsigned_bytes.md:28:3 (in copy_u)` proof step tactic 3 &gt; have body tactic 2 &gt; have body tactic 1 &gt; intro arm … | `cargo run --release --bin click -- audit mdtests/memcpy_then_terminator_keeps_copied_unsigned_bytes.md` |

## Failures sharing a diagnostic

- 4 × this expression reads a model field of a resource instance the state does not hold: `examples/cpp-stack/stack.click:104:13`, `mdtests/cpp_generic_resource_checked_once.md:182:13`, `mdtests/cpp_generic_stack_is_a_container.md:181:13`, `mdtests/refuted_implication_after_stack_pop.md:96:13`
- 3 × Rust integer literal syntax requires a Rust sidecar: `mdtests/solve_plans_a_narrow_comparison_through_its_operation_identity.md:18:5`, `mdtests/solve_plans_a_narrow_comparison_through_its_operation_identity.md:24:5`, `mdtests/solve_plans_a_narrow_comparison_through_its_operation_identity.md:43:5`
- 2 × unexpected character `…``: `mdtests/cpp_a_member_reference_parameter_retains_its_member_equality.md:21:5`, `mdtests/cpp_a_member_reference_parameter_retains_its_member_equality_full.md:23:5`
- 2 × elaboration could not type this constructor: `mdtests/rb_next.md:418:9`, `mdtests/rb_prev.md:286:9`
- 2 × elaboration could not type…: `mdtests/rb_next.md:997:21`, `mdtests/rb_prev.md:865:21`

## Persisting failures

| Check | First line | Reproduce |
|---|---|---|
| audit `examples/cpp-stack/stack.click:104:13` | retained replay: `stack.click:100:3 (in Stack&lt;int&gt;::pop)` proof step have body tactic 1 &gt; have body tactic 1: could not lower `have` proposition: this expression reads a model field of a resource instance the state does not hold | `cargo run --release --bin click -- audit --claim examples/cpp-stack/stack.click:104:13 examples/cpp-stack/stack.click` |
| audit `mdtests/authority_symbolic_batch_retirement.md:48:1` | retained replay: `authority_symbolic_batch_retirement.md:48:3 (in run)` proof step tactic 1: `requires 0 &lt;= (to_integer(n) + to_integer(m))` matches no obligation this step leaves open: it does not require it; it leaves open `at(function.entry, defined((n + m)))`, `0 &lt;= (n + m)` | `cargo run --release --bin click -- audit --claim mdtests/authority_symbolic_batch_retirement.md:48:1 mdtests/authority_symbolic_batch_retirement.md` |
| audit `mdtests/cpp_a_member_reference_parameter_retains_its_member_equality.md:21:5` | expanded source: could not locate `cpp_a_member_reference_parameter_retains_its_member_equality.md:21:5` in the rewritten sidecar: line 14, column 45: unexpected character ``` | `cargo run --release --bin click -- audit --claim mdtests/cpp_a_member_reference_parameter_retains_its_member_equality.md:21:5 mdtests/cpp_a_member_reference_parameter_retains_its_member_equality.md` |
| audit `mdtests/cpp_a_member_reference_parameter_retains_its_member_equality_full.md:23:5` | expanded source: could not locate `cpp_a_member_reference_parameter_retains_its_member_equality_full.md:23:5` in the rewritten sidecar: line 16, column 45: unexpected character ``` | `cargo run --release --bin click -- audit --claim mdtests/cpp_a_member_reference_parameter_retains_its_member_equality_full.md:23:5 mdtests/cpp_a_member_reference_parameter_retains_its_member_equality_full.md` |
| audit `mdtests/cpp_generic_class_state_in_a_resource.md:201:13` | retained replay: `cpp_generic_class_state_in_a_resource.md:197:3 (in Stack&lt;T&gt;::pop)` proof step have body tactic 1 &gt; have body tactic 3 &gt; have body tactic 1: `close()` failed for `cpp_generic_class_state_in_a_resource.md:197:3 (in Stack&lt;T&gt;::pop)`: could not establish `to_integer(old((this-&gt;count as… | `cargo run --release --bin click -- audit --claim mdtests/cpp_generic_class_state_in_a_resource.md:201:13 mdtests/cpp_generic_class_state_in_a_resource.md` |
| audit `mdtests/cpp_generic_resource_checked_once.md:182:13` | retained replay: `cpp_generic_resource_checked_once.md:178:3 (in Stack&lt;T&gt;::pop)` proof step have body tactic 1 &gt; have body tactic 1: could not lower `have` proposition: this expression reads a model field of a resource instance the state does not hold | `cargo run --release --bin click -- audit --claim mdtests/cpp_generic_resource_checked_once.md:182:13 mdtests/cpp_generic_resource_checked_once.md` |
| audit `mdtests/cpp_generic_stack_is_a_container.md:181:13` | retained replay: `cpp_generic_stack_is_a_container.md:177:3 (in Stack&lt;T&gt;::pop)` proof step have body tactic 1 &gt; have body tactic 1: could not lower `have` proposition: this expression reads a model field of a resource instance the state does not hold | `cargo run --release --bin click -- audit --claim mdtests/cpp_generic_stack_is_a_container.md:181:13 mdtests/cpp_generic_stack_is_a_container.md` |
| audit `mdtests/finishing_inside_with_checks_resource_restoration.md:39:27` | retained replay: `finishing_inside_with_checks_resource_restoration.md:30:3 (in pick)` proof step tactic 9: no `if` arm reaches the continuation. Prove the postconditions inside the returning arms | `cargo run --release --bin click -- audit --claim mdtests/finishing_inside_with_checks_resource_restoration.md:39:27 mdtests/finishing_inside_with_checks_resource_restoration.md` |
| audit `mdtests/rb_next.md:418:9` | retained replay: rb_next.md: `rb_next.md:415:5 (in list_ends_with_cons_nonempty)` proof step tactic 1: could not lower `rewrite` equality: pure theorem `rb_next.md:415:5 (in list_ends_with_cons_nonempty)`: internal error: elaboration could not type this constructor | `cargo run --release --bin click -- audit --claim mdtests/rb_next.md:418:9 mdtests/rb_next.md` |
| audit `mdtests/rb_next.md:997:21` | retained replay: rb_next.md: `rb_next.md:990:5 (in list_ends_then_adjacent)` proof step tactic 1 &gt; case arm tactic 2 &gt; then arm tactic 1 &gt; have body tactic 2: could not lower `rewrite` equality: pure theorem `rb_next.md:990:5 (in list_ends_then_adjacent)`: internal error: elaboration could not type… | `cargo run --release --bin click -- audit --claim mdtests/rb_next.md:997:21 mdtests/rb_next.md` |
| audit `mdtests/rb_prev.md:286:9` | retained replay: rb_prev.md: `rb_prev.md:283:5 (in list_ends_with_cons_nonempty)` proof step tactic 1: could not lower `rewrite` equality: pure theorem `rb_prev.md:283:5 (in list_ends_with_cons_nonempty)`: internal error: elaboration could not type this constructor | `cargo run --release --bin click -- audit --claim mdtests/rb_prev.md:286:9 mdtests/rb_prev.md` |
| audit `mdtests/rb_prev.md:865:21` | retained replay: rb_prev.md: `rb_prev.md:858:5 (in list_ends_then_adjacent)` proof step tactic 1 &gt; case arm tactic 2 &gt; then arm tactic 1 &gt; have body tactic 2: could not lower `rewrite` equality: pure theorem `rb_prev.md:858:5 (in list_ends_then_adjacent)`: internal error: elaboration could not type… | `cargo run --release --bin click -- audit --claim mdtests/rb_prev.md:865:21 mdtests/rb_prev.md` |
| audit `mdtests/refuted_implication_after_stack_pop.md:96:13` | retained replay: `refuted_implication_after_stack_pop.md:92:3 (in pop)` proof step have body tactic 1 &gt; have body tactic 1: could not lower `have` proposition: this expression reads a model field of a resource instance the state does not hold | `cargo run --release --bin click -- audit --claim mdtests/refuted_implication_after_stack_pop.md:96:13 mdtests/refuted_implication_after_stack_pop.md` |
| audit `mdtests/solve_plans_a_narrow_comparison_through_its_operation_identity.md:18:5` | expanded source: could not locate `solve_plans_a_narrow_comparison_through_its_operation_identity.md:18:5` in the rewritten sidecar: solve_plans_a_narrow_comparison_through_its_operation_identity.md:67: Rust integer literal syntax requires a Rust sidecar | `cargo run --release --bin click -- audit --claim mdtests/solve_plans_a_narrow_comparison_through_its_operation_identity.md:18:5 mdtests/solve_plans_a_narrow_comparison_through_its_operation_identity.md` |
| audit `mdtests/solve_plans_a_narrow_comparison_through_its_operation_identity.md:24:5` | expanded source: could not locate `solve_plans_a_narrow_comparison_through_its_operation_identity.md:24:5` in the rewritten sidecar: solve_plans_a_narrow_comparison_through_its_operation_identity.md:73: Rust integer literal syntax requires a Rust sidecar | `cargo run --release --bin click -- audit --claim mdtests/solve_plans_a_narrow_comparison_through_its_operation_identity.md:24:5 mdtests/solve_plans_a_narrow_comparison_through_its_operation_identity.md` |
| audit `mdtests/solve_plans_a_narrow_comparison_through_its_operation_identity.md:43:5` | expanded source: could not locate `solve_plans_a_narrow_comparison_through_its_operation_identity.md:43:5` in the rewritten sidecar: solve_plans_a_narrow_comparison_through_its_operation_identity.md:94: Rust integer literal syntax requires a Rust sidecar | `cargo run --release --bin click -- audit --claim mdtests/solve_plans_a_narrow_comparison_through_its_operation_identity.md:43:5 mdtests/solve_plans_a_narrow_comparison_through_its_operation_identity.md` |
| clippy `clippy` | cargo clippy exited with 101 | `cargo clippy --all-targets -- -D warnings` |
| integration `cjson` | internal error: entered unreachable code: integer address observed at machine format Int32 | `scripts/integrations.sh cjson` |

## Fixed since the previous night

- `audit:/tmp/click-rust-fixture-80354-0/borrow.click:290:81`
- `audit:/tmp/click-rust-fixture-part-77967-0/design/adler32/project/adler2/borrow.click:5388:48`
- `audit:/tmp/click-rust-fixture-part-97164-0/design/adler32/project/adler2/borrow.click:3675:48`

## Failing last night, not run tonight

- `mdtest:call_rejects_lending_the_allocation_it_transfers.md`
- `mdtest:viewed_memory_call_frame_rejects_an_iterated_owner_borrow.md`
- `test:clicklang kernel::proof::equality_rewrite::tests::scaling_tests::checked_rewrite_does_not_scan_or_rebuild_ambient_facts`
- `test:clicklang kernel::proof::equality_rewrite::tests::scaling_tests::cited_read_rewrite_requires_unchanged_cells_and_its_named_premise`
- `test:clicklang kernel::proof::equality_rewrite::tests::scaling_tests::native_equality_rewrite_preserves_wide_order_and_truth_value`
- `test:clicklang kernel::proof::facts::held_separation_tests::scaling_tests::held_separation_transitive_alias_uses_the_shared_resource_index`
- `test:clicklang languages::rust::charon::tests::scaling_tests::charon_chunk_metadata_work_is_independent_of_input_length`
- `test:clicklang surface::integer_conversions::tests::division_intervals_expand_without_normalization`
- `test:clicklang surface::integer_conversions::tests::product_bounds_expand_to_explicit_library_applications`
- `test:clicklang surface::integer_conversions::tests::uint32_small_remainder_expands_and_requires_strict_unsigned_evidence`
- `test:clicklang surface::proof::proof_object::tests::scaling_tests::cursor_execution_load_binding_work_is_deterministic_and_output_sized`
- `test:clicklang surface::proof::proof_object::tests::selected_disjunction_solve_retains_checked_cases_and_scales`
- `test:clicklang surface::proof::raise_lower_audit::tests::a_declared_composite_resource_fact_round_trips`
- `test:clicklang surface::proof::raise_lower_audit::tests::a_match_rewritten_onto_a_constructor_round_trips`
- `test:clicklang surface::proof::raise_lower_audit::tests::a_static_array_element_at_a_loop_index_raises_its_index`
- `test:clicklang surface::proof::raise_lower_audit::tests::an_unlowered_fact_records_the_lowering_error_as_its_reason`
- `test:clicklang surface::proof::raise_lower_audit::tests::native_equalities_over_retained_folds_raise_as_integer_observations`
- `test:clicklang surface::proof::raise_lower_audit::tests::reads_through_a_call_result_round_trip`
- `test:clicklang surface::proof::raise_lower_census::tests::joined_structural_read_goals_keep_a_raisable_memory_version`
- `test:clicklang surface::proof::resources::v11_resource_dependency_tests::authority_body_read_projection_retires_only_its_owned_observations`
- `test:clicklang surface::proof::surface_synthesis::tests::low_word_casts_in_conditionals_round_trip_after_rewrite`
- `test:clicklang surface::proof::surface_synthesis::tests::signed_variable_arithmetic_in_conditionals_round_trips_after_rewrite`
- `test:clicklang surface::proof::surface_synthesis::tests::wrapping_add_subtract_in_conditionals_round_trip_after_rewrite`
- `test:clicklang surface::proof::surface_synthesis::tests::wrapping_product_in_conditionals_round_trip_after_rewrite`
- `test:clicklang surface::tests::authority_transfer_wrapper_tests::authority_transfer_wrapper_memory_frame_cannot_supply_missing_or_duplicate_children`
- `test:clicklang surface::tests::diagnostic_tests::scaling_tests::wide_loop_invariant_bundle_expansion_work_scales_with_members`
- `test:clicklang surface::tests::expansion_tests::branch_join_expands_returned_read_with_preservation`
- `test:clicklang surface::tests::expansion_tests::cpp_generic_field_reads_through_an_object_field_expand_and_replay`
- `test:clicklang surface::tests::expansion_tests::field_copy_and_array_loop_expand_without_fact_transport`
- `test:clicklang surface::tests::expansion_tests::iterated_owner_borrow_still_refuses_without_transport`
- `test:clicklang surface::tests::expansion_tests::returned_struct_pointer_lemmas_survive_expansion_and_retained_verification`
- `test:clicklang surface::tests::expansion_tests::tactic_argument_obligation_expands_and_replays_without_implicit_solve`
- `test:clicklang surface::tests::loop_tests::a_pointer_field_read_at_a_loop_head_raises_at_the_next_recorded_point`
- `test:clicklang surface::tests::preservation::preserve_checks_byte_reads_without_search`
- `test:clicklang surface::tests::scaling_tests::atomic_evidence_without_one_source_cites_connected_facts`
- `test:clicklang surface::tests::scaling_tests::post_return_function_equations_scale_with_explicit_unfolds`
- `test:clicklang surface::tests::scaling_tests::signed_store_order_expansion_reuses_bounds`
- `test:clicklang surface::tests::surface_syntax::signed_arithmetic_smart_planner_handles_deep_supported_terms_iteratively`
- `test:clicklang surface::tests::tactic_tests::statement_steps::scaling_tests::prepared_call_obligations_execute_once_as_contract_and_context_grow`
- `test:clicklang surface::verification::artifact_identity_tests::consuming_the_composite_recovers_the_owner`
- `test:clicklang surface::verification::artifact_identity_tests::unfold_keeps_the_escaped_borrow_held`
- `test:clicklang::bin/click expand::tests::a_large_certificate_expands_within_separate_phase_budgets`
- `test:clicklang::bin/click tests::trace_of_a_failed_read_equality_keeps_the_refusal_labels`
- `test:clicklang::bin/click tests::verification_preserves_diagnoses_through_loop_and_contract_wrappers`
- `test:clicklang::bitcoin_core_money_range pinned_bitcoin_read32_serialization_expands_all_bodies`
- `test:clicklang::bitcoin_core_money_range pinned_spanreader_read_verifies_and_replays_both_outcomes_offline`
- `test:clicklang::compiler_import pinned_zlib_canonical_seed_matches_checked_shared_specification_offline`
- `test:clicklang::compiler_import pinned_zlib_full_stream_matches_checked_shared_specification_offline`
- `test:clicklang::compiler_import pinned_zlib_incremental_c_matches_checked_shared_specification_offline`
- `test:clicklang::compiler_import pinned_zlib_stream_matches_checked_shared_specification_offline`
- `test:clicklang::cpp_import overlapping_scope_destroys_inner_before_outer_on_every_exit`
- `test:clicklang::cpp_import signed_division_correction_covers_rounding_directions_and_boundary_cases`
- `test:clicklang::cpp_import two_constructed_objects_are_destroyed_in_reverse_order_on_every_return`
- `test:clicklang::rust_import adler2_helpers::adler32_prepared_demonstration_verifies_offline`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_general_compute_tools_recheck_original_contract`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_incremental_client_tools_check_all_original_bodies`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_resumed_client_tools_check_all_original_bodies`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_rejects_false_tail_state_and_ranking`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_rejects_false_vector_prefix_a`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_tools_recheck_original_contract`
- `test:clicklang::rust_import charon_assignment_operators_cli_tools_recheck_expanded_certificates`
- `test:clicklang::rust_import charon_held_value_local_lowers_at_a_point_after_its_scope`
- `test:clicklang::rust_import charon_held_value_locals_are_spelled_by_name`
- `test:clicklang::rust_import charon_local_record_receiver_requirements_replay`
- `test:clicklang::rust_import charon_stack_transport_repairs_expand_and_replay`
- `test:clicklang::rust_import chunks_exact_is_proved_from_its_fields`
- `test:clicklang::rust_import rust_chunks_exact_remainder_metadata_and_bytes`
- `test:clicklang::rust_import rust_sidecar_slices_in_rust_syntax_verify`
- `test:clicklang::rust_import rust_u16_arithmetic_checks_its_own_width`

## Lowering audits

Fact-stability `differs` and `paths` fail the night; the raise/lower counts are tracked, and a rise in any outcome but `same` is flagged.

| Audit | Outcome | Tonight | Previous | Change |
|---|---|---|---|---|
| fact-stability | `failing` | 0 | 0 | +0 |
| fact-stability | `checked` | 922479 | 924329 | -1850 |
| fact-stability | `tracked` | 224 | 234 | -10 |
| fact-stability | `unexpected` | 6 | 0 | **+6** (rose) |
| fact-stability | `read-resolved` | 1 | 1 | +0 |
| fact-stability | `refused` | 224 | 234 | -10 |
| raise-lower | `failing` | 12 | 0 | **+12** (rose) |
| raise-lower | `checked` | 166318 | 166350 | -32 |
| raise-lower | `tracked` | 0 | 0 | +0 |
| raise-lower | `unexpected` | 6 | 0 | **+6** (rose) |
| raise-lower | `differs` | 3 |  |  |
| raise-lower | `same` | 166306 | 166350 | -44 |
| raise-lower | `unlowered` | 1 |  |  |
| raise-lower | `unraised` | 8 |  |  |

## Audits

- fact-stability: **0 failing** of 922479 checked (+0 since the previous night); 224 tracked; 6 containers did not verify as expected
- raise-lower: **12 failing** of 166318 checked (+12 since the previous night); 0 tracked; 6 containers did not verify as expected

Every failure, with its first night and the command that reproduces it, is in `failures.tsv` beside this report (`git show FETCH_HEAD:failures.tsv`).

### New tonight

| Id | Audit | Outcome | Kind | Container | Claim or site | Fact | Reproduce |
|---|---|---|---|---|---|---|---|
| `0cfec4841eeb` | raise-lower | `differs` | `ResourceSeparate` | `mdtests/cpp_preserve_names_an_ambiguous_read.md` | `cpp_preserve_names_an_ambiguous_read.md:59:3` | `separate(memory(<temporary storage>.storage(implicit)[0..1]), memory(view.data[0..size]))` | `click audit raise-lower --claim cpp_preserve_names_an_ambiguous_read.md:59:3 mdtests/cpp_preserve_names_an_ambiguous_read.md` |
| `1062f2c9e4d1` | raise-lower | `unlowered` | `condition:Compare(uint8 ==)` | `mdtests/snprintf_call_map_names_a_local_c_string.md` | `snprintf_call_map_names_a_local_c_string.md:16:3` | `*(byte_offset("out.c"::run.local(0).storage(implicit), uint64((if 0 > 0 { click::c::stdio::string_size(List::Nil, -1) } else { 0u64 })) * 1)) == 0` | `click audit raise-lower --claim snprintf_call_map_names_a_local_c_string.md:16:3 mdtests/snprintf_call_map_names_a_local_c_string.md` |
| `237d69dcaabf` | expansion | `failed` | `site` | `mdtests/authority_two_control_birth_helpers.md` | `mdtests/authority_two_control_birth_helpers.md` | `Click could not express the requirement for implicit proof search` | `cargo run --release --bin click -- audit mdtests/authority_two_control_birth_helpers.md` |
| `282e2f541a81` | raise-lower | `unraised` | `condition:Compare(uint8 ==)` | `examples/string-get-size/string_get_size.click` | `string_get_size.click:340:3` | `click::c::stdio::padded_digit(remainder as uint64, 3u64, 48u8, 0u64) != 0` | `click audit raise-lower --claim string_get_size.click:340:3 examples/string-get-size/string_get_size.click` |
| `29256cb2c90c` | raise-lower | `unraised` | `condition:Compare(uint8 <=)` | `examples/string-get-size/string_get_size.click` | `string_get_size.click:340:3` | `click::c::stdio::padded_digit(remainder as uint64, 3u64, 48u8, 0u64) <= at(statement(22).statement(0).effect, *(byte_offset("string_get_size.c"::string_get_size.local(5).storage(lifetime, 5), 1)))` | `click audit raise-lower --claim string_get_size.click:340:3 examples/string-get-size/string_get_size.click` |
| `4ecb105abecb` | expansion | `failed` | `site` | `examples/rbtree/rbtree-augmented/rbtree_size_propagate.click` | `examples/rbtree/rbtree-augmented/rbtree_size_propagate.click` | ``rbtree-augmented/rbtree_size_propagate.click:38:3 (in sized_propagate)` proof step implicit step (implicit tail): `rbtree-augmented/rbtree_size_propagate.click:38:3 (in sized_propagate)` path 0, tactic 1: checked outcome `implicit tail` search did not retain a complete proof for `rbtree-augmented/…` | `cargo run --release --bin click -- audit examples/rbtree/rbtree-augmented/rbtree_size_propagate.click` |
| `5355b1527cd2` | raise-lower | `differs` | `condition:Compare(uint8 ==)` | `mdtests/snprintf_call_map_names_a_local_c_string.md` | `snprintf_call_map_names_a_local_c_string.md:16:3` | `*(byte_offset("out.c"::run.local(0).storage(implicit), uint64((if 0 > 0 { click::c::stdio::string_size(List::Nil, -1) } else { click::c::stdio::output_size(click::c::stdio::buffer_fields(at(<state A>, "out.c"::run.string_literal(0)), 1u64, 1, List::Cons(VarArg::CharPtr(&tmp), List::Nil), List::Cons(` | `click audit raise-lower --claim snprintf_call_map_names_a_local_c_string.md:16:3 mdtests/snprintf_call_map_names_a_local_c_string.md` |
| `6194b52cbd7f` | raise-lower | `unraised` | `condition:Compare(uint8 ==)` | `examples/string-get-size/string_get_size.click` | `string_get_size.click:340:3` | `click::c::stdio::padded_digit(remainder as uint64, 3u64, 48u8, 1u64) != 0` | `click audit raise-lower --claim string_get_size.click:340:3 examples/string-get-size/string_get_size.click` |
| `6bed5a015774` | raise-lower | `unraised` | `condition:Compare(uint8 ==)` | `mdtests/a_string_literal_provides_its_c_string_view.md` | `a_string_literal_provides_its_c_string_view.md:199:3` | `*(byte_offset("literal_views.c"::prefix.string_literal(1), uint64(click::c::stdio::string_size(List::Cons(1u64, List::Nil), 0)) * 1)) == 0` | `click audit raise-lower --claim a_string_literal_provides_its_c_string_view.md:199:3 mdtests/a_string_literal_provides_its_c_string_view.md` |
| `6e31bab95333` | raise-lower | `unraised` | `condition:Compare(uint8 ==)` | `mdtests/a_string_literal_provides_its_c_string_view.md` | `a_string_literal_provides_its_c_string_view.md:113:3` | `*(byte_offset("literal_views.c"::separator.string_literal(1), uint64(click::c::stdio::string_size(List::Cons(0u64, List::Nil), 0)) * 1)) == 0` | `click audit raise-lower --claim a_string_literal_provides_its_c_string_view.md:113:3 mdtests/a_string_literal_provides_its_c_string_view.md` |
| `734e4c12357c` | raise-lower | `unraised` | `condition:Compare(uint8 <=)` | `examples/string-get-size/string_get_size.click` | `string_get_size.click:340:3` | `click::c::stdio::padded_digit(remainder as uint64, 3u64, 48u8, 1u64) <= at(statement(22).statement(0).effect, *(byte_offset("string_get_size.c"::string_get_size.local(5).storage(lifetime, 5), 2)))` | `click audit raise-lower --claim string_get_size.click:340:3 examples/string-get-size/string_get_size.click` |
| `83a25beeb34a` | expansion | `failed` | `site` | `examples/string-get-size/string_get_size.click` | `examples/string-get-size/string_get_size.click` | `the verification-session thread stopped during verification-session initialization` | `cargo run --release --bin click -- audit examples/string-get-size/string_get_size.click` |
| `8bd5ce9105fe` | expansion | `failed` | `site` | `/tmp/click-rust-fixture-81841-0/borrow.click` | `/tmp/click-rust-fixture-81841-0/borrow.click:290:81` | `cold replay: `borrow.click:290:81 (in local)` tactic 48: `have` failed for `result == ((((a * 2u32) % 7u32) ^ ((b * 2u32) % 7u32)) as u32)`: `borrow.click:290:81 (in local)` proof step tactic 48 > have body tactic 1: `close()` requires the current goal as an available semantic fact: current goal is…` | `cargo run --release --bin click -- audit --claim /tmp/click-rust-fixture-81841-0/borrow.click:290:81 /tmp/click-rust-fixture-81841-0/borrow.click` |
| `9c643d12211a` | raise-lower | `differs` | `condition:Compare(int64 ==)` | `mdtests/int64_conversion_from_an_unsigned_long_wraps_modulo_2_to_the_64.md` | `int64_conversion_from_an_unsigned_long_wraps_modulo_2_to_the_64.md:18:5` | `x == -1i64` | `click audit raise-lower --claim int64_conversion_from_an_unsigned_long_wraps_modulo_2_to_the_64.md:18:5 mdtests/int64_conversion_from_an_unsigned_long_wraps_modulo_2_to_the_64.md` |
| `a0405c91483a` | raise-lower | `unraised` | `condition:Compare(uint8 ==)` | `mdtests/a_string_literal_provides_its_c_string_view.md` | `a_string_literal_provides_its_c_string_view.md:113:3` | `*(byte_offset("literal_views.c"::separator.string_literal(2), uint64(click::c::stdio::string_size(List::Cons(1u64, List::Nil), 0)) * 1)) == 0` | `click audit raise-lower --claim a_string_literal_provides_its_c_string_view.md:113:3 mdtests/a_string_literal_provides_its_c_string_view.md` |
| `b4b686cdc40e` | expansion | `failed` | `site` | `mdtests/memcpy_then_terminator_keeps_copied_unsigned_bytes.md` | `mdtests/memcpy_then_terminator_keeps_copied_unsigned_bytes.md` | ``memcpy_then_terminator_keeps_copied_unsigned_bytes.md:28:3 (in copy_u)` tactic 3: `have` failed for `click::bytes::equal(dst, 0u64, src, 0u64, 4u64)`: `memcpy_then_terminator_keeps_copied_unsigned_bytes.md:28:3 (in copy_u)` proof step tactic 3 > have body tactic 2 > have body tactic 1 > intro arm …` | `cargo run --release --bin click -- audit mdtests/memcpy_then_terminator_keeps_copied_unsigned_bytes.md` |
| `ca8e8ce5e4b1` | expansion | `failed` | `site` | `examples/rbtree/rbtree-augmented/rbtree_size_recompute_model.click` | `examples/rbtree/rbtree-augmented/rbtree_size_recompute_model.click:58:49` | `expansion: `rbtree-augmented/rbtree_size_recompute_model.click:56:5 (in compute_size_restores_subtree_size)` tactic 44: `have` failed for `result == 0 or sized_value(checked.model) == sized_value(old(tree.model))`: `rbtree-augmented/rbtree_size_recompute_model.click:56:5 (in compute_size_restores_s…` | `cargo run --release --bin click -- audit --claim examples/rbtree/rbtree-augmented/rbtree_size_recompute_model.click:58:49 examples/rbtree/rbtree-augmented/rbtree_size_recompute_model.click` |
| `d50e4566d1e4` | expansion | `failed` | `site` | `mdtests/memcpy_then_terminator_keeps_copied_bytes.md` | `mdtests/memcpy_then_terminator_keeps_copied_bytes.md` | ``memcpy_then_terminator_keeps_copied_bytes.md:25:3 (in copy_n)` tactic 3: `have` failed for `click::bytes::equal(dst, 0u64, src, 0u64, n)`: `memcpy_then_terminator_keeps_copied_bytes.md:25:3 (in copy_n)` proof step tactic 3 > have body tactic 2 > have body tactic 1 > intro arm tactic 8 > have body …` | `cargo run --release --bin click -- audit mdtests/memcpy_then_terminator_keeps_copied_bytes.md` |
| `df5f59f345a6` | raise-lower | `unraised` | `condition:Compare(uint8 ==)` | `mdtests/a_string_literal_provides_its_c_string_view.md` | `a_string_literal_provides_its_c_string_view.md:64:3` | `*(byte_offset("literal_views.c"::unit.string_literal(1), uint64(click::c::stdio::string_size(List::Cons(2u64, List::Nil), 0)) * 1)) == 0` | `click audit raise-lower --claim a_string_literal_provides_its_c_string_view.md:64:3 mdtests/a_string_literal_provides_its_c_string_view.md` |
| `f02d9f8be8be` | expansion | `failed` | `site` | `mdtests/c_decreases_memory_measure_recursion.md` | `mdtests/c_decreases_memory_measure_recursion.md` | ``c_decreases_memory_measure_recursion.md:36:3 (in drain)` tactic 4: `have` failed for `head(box) < old(head(box))`: `c_decreases_memory_measure_recursion.md:36:3 (in drain)` proof step tactic 4 > have body tactic 2: `close()` failed for `c_decreases_memory_measure_recursion.md:36:3 (in drain)`: cou…` | `cargo run --release --bin click -- audit mdtests/c_decreases_memory_measure_recursion.md` |

### By shape

| Audit | Outcome | Kind | Failures | New | Example | Reproduce the example |
|---|---|---|---|---|---|---|
| expansion | `failed` | `site` | 24 | 8 | `/tmp/click-rust-fixture-81841-0/borrow.click`: `cold replay: `borrow.click:290:81 (in local)` tactic 48: `have` failed for `result == ((((a * 2u32) % 7u32) ^ ((b * 2u32) % 7u32)) as u32)`: `borrow.click:290:81 (in local)` proof step tactic 48 > have body tactic 1: `close()` requires the current goal as an available semantic fact: current goal is…` | `cargo run --release --bin click -- audit --claim /tmp/click-rust-fixture-81841-0/borrow.click:290:81 /tmp/click-rust-fixture-81841-0/borrow.click` |
| raise-lower | `unraised` | `condition:Compare(uint8 ==)` | 6 | 6 | `examples/string-get-size/string_get_size.click`: `click::c::stdio::padded_digit(remainder as uint64, 3u64, 48u8, 0u64) != 0` | `click audit raise-lower --claim string_get_size.click:340:3 examples/string-get-size/string_get_size.click` |
| raise-lower | `unraised` | `condition:Compare(uint8 <=)` | 2 | 2 | `examples/string-get-size/string_get_size.click`: `click::c::stdio::padded_digit(remainder as uint64, 3u64, 48u8, 0u64) <= at(statement(22).statement(0).effect, *(byte_offset("string_get_size.c"::string_get_size.local(5).storage(lifetime, 5), 1)))` | `click audit raise-lower --claim string_get_size.click:340:3 examples/string-get-size/string_get_size.click` |
| raise-lower | `differs` | `ResourceSeparate` | 1 | 1 | `mdtests/cpp_preserve_names_an_ambiguous_read.md`: `separate(memory(<temporary storage>.storage(implicit)[0..1]), memory(view.data[0..size]))` | `click audit raise-lower --claim cpp_preserve_names_an_ambiguous_read.md:59:3 mdtests/cpp_preserve_names_an_ambiguous_read.md` |
| raise-lower | `differs` | `condition:Compare(int64 ==)` | 1 | 1 | `mdtests/int64_conversion_from_an_unsigned_long_wraps_modulo_2_to_the_64.md`: `x == -1i64` | `click audit raise-lower --claim int64_conversion_from_an_unsigned_long_wraps_modulo_2_to_the_64.md:18:5 mdtests/int64_conversion_from_an_unsigned_long_wraps_modulo_2_to_the_64.md` |
| raise-lower | `differs` | `condition:Compare(uint8 ==)` | 1 | 1 | `mdtests/snprintf_call_map_names_a_local_c_string.md`: `*(byte_offset("out.c"::run.local(0).storage(implicit), uint64((if 0 > 0 { click::c::stdio::string_size(List::Nil, -1) } else { click::c::stdio::output_size(click::c::stdio::buffer_fields(at(<state A>, "out.c"::run.string_literal(0)), 1u64, 1, List::Cons(VarArg::CharPtr(&tmp), List::Nil), List::Cons(` | `click audit raise-lower --claim snprintf_call_map_names_a_local_c_string.md:16:3 mdtests/snprintf_call_map_names_a_local_c_string.md` |
| raise-lower | `unlowered` | `condition:Compare(uint8 ==)` | 1 | 1 | `mdtests/snprintf_call_map_names_a_local_c_string.md`: `*(byte_offset("out.c"::run.local(0).storage(implicit), uint64((if 0 > 0 { click::c::stdio::string_size(List::Nil, -1) } else { 0u64 })) * 1)) == 0` | `click audit raise-lower --claim snprintf_call_map_names_a_local_c_string.md:16:3 mdtests/snprintf_call_map_names_a_local_c_string.md` |

## Slowest checks

| Check | Time |
|---|---|
| `integration:cjson` | 42.0s |
| `integration:json-c-string-data` | 5.0s |
| `integration:json-c-version` | 4.0s |
| `integration:json-c-string-length` | 4.0s |
| `integration:json-c-string-getter` | 4.0s |
| `integration:json-c-array-list` | 4.0s |
| `integration:json-c-array-index` | 4.0s |
| `integration:json-c-array-delete-tail` | 4.0s |
| `integration:json-c-array-delete-invalid` | 4.0s |

