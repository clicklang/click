# Nightly 2026-12-18 at 902b20842820

Run: https://github.com/clicklang/click/actions/runs/50296587959
**34 failing**: 33 new, 1 persisting; 100 fixed since 91b01ae26e7a

| Job or phase | Result | Time |
|---|---|---|
| job `slow-tests` | failure | |
| job `expansion-audit` | failure | |
| job `raise-lower-audit` | success | |
| job `fact-stability-audit` | success | |
| job `integrations` | success | |
| `expansion` | exit 1 | 55m48s |
| `fact-stability` | passed | 3m33s |
| `raise-lower` | passed | 3m42s |
| `clippy` | passed | 3m47s |
| `tests-1/3` | exit 100 | 2h31m |
| `fixtures` | exit 100 | 41m41s |
| `tests-2/3` | exit 100 | 2h12m |
| `tests-3/3` | exit 100 | 1h58m |

## New failures

| Check | First line | Reproduce |
|---|---|---|
| audit `examples/rbtree/rbtree-augmented/rbtree_size_recompute_model.click` | rbtree-augmented/rbtree_size_recompute_model.click: verification budget exhausted inside tactic `implicit closer` in `rbtree-augmented/rbtree_size_recompute_model.click:56:5` exhausted its deterministic smart work budget after 2000001 units (2000000 limit; statement 0, source tactic 94) | `cargo run --release --bin click -- audit examples/rbtree/rbtree-augmented/rbtree_size_recompute_model.click` |
| audit `examples/rbtree/rbtree-erase/rbtree_erase_color_flips_red_all.click` | verification budget exhausted inside tactic `implicit closer` in `rbtree-erase/rbtree_erase_color_flips_red_all.click:1426:3` exhausted its deterministic smart work budget after 2000001 units (2000000 limit; statement 76, source tactic 883) | `cargo run --release --bin click -- audit examples/rbtree/rbtree-erase/rbtree_erase_color_flips_red_all.click` |
| audit `mdtests/cpp_class_template_const_overloads.md:56:1` | retained replay: `cpp_class_template_const_overloads.md:56:3 (in pick)` proof step tactic 2: `requires separate(memory((&amp;counted)[0..4]), memory((&amp;plain)[0..4]))` matches no obligation this step leaves open: it does not require it; it leaves open `counted.reads &lt; 1000u64`, `aligned(&amp;counted, 8)`, `… | `cargo run --release --bin click -- audit --claim mdtests/cpp_class_template_const_overloads.md:56:1 mdtests/cpp_class_template_const_overloads.md` |
| audit `mdtests/model_payload_null_pointer.md` | the verification-session thread stopped during verification-session initialization | `cargo run --release --bin click -- audit mdtests/model_payload_null_pointer.md` |
| audit `mdtests/partial_join_return_bare_close.md:62:31` | expansion: proof expansion is unavailable for `by_match`: distinct certified paths have no surface branch condition | `cargo run --release --bin click -- audit --claim mdtests/partial_join_return_bare_close.md:62:31 mdtests/partial_join_return_bare_close.md` |
| audit `mdtests/rb_replace_node_with_children.md` | `rb_replace_node_with_children.md:240:3 (in rb_replace_node)` tactic 104: `have` failed for `new-&gt;rb_right-&gt;__rb_parent_color == at(statement(4).entry, new-&gt;rb_right-&gt;__rb_parent_color)`: `rb_replace_node_with_children.md:240:3 (in rb_replace_node)` proof step tactic 104 &gt; have body tactic 1: `rewr… | `cargo run --release --bin click -- audit mdtests/rb_replace_node_with_children.md` |
| audit `mdtests/rewrite_pointer_null_into_an_address.md:72:17` | retained replay: the verification-session thread stopped during rewritten-sidecar verification | `cargo run --release --bin click -- audit --claim mdtests/rewrite_pointer_null_into_an_address.md:72:17 mdtests/rewrite_pointer_null_into_an_address.md` |
| audit `mdtests/solve_drops_a_conjunct_of_a_guarded_memset_postcondition.md:28:1` | retained replay: `solve_drops_a_conjunct_of_a_guarded_memset_postcondition.md:28:3 (in fill)` tactic 2: `have` failed for `click::bytes::all_equal(dst, 0u64, 4u64, 7u8)`: `solve_drops_a_conjunct_of_a_guarded_memset_postcondition.md:28:3 (in fill)` proof step tactic 2 &gt; have body tactic 2 &gt; have bod… | `cargo run --release --bin click -- audit --claim mdtests/solve_drops_a_conjunct_of_a_guarded_memset_postcondition.md:28:1 mdtests/solve_drops_a_conjunct_of_a_guarded_memset_postcondition.md` |
| audit `mdtests/strcmp_content.md:42:9` | retained replay: `strcmp_content.md:38:3 (in empty)` tactic 1: `have` failed for `click::bytes::same_content(((("compare.c"::empty.string_literal(0) as (int8 *)) as (int8 *)) as (const uint8 *)), 0u64, ((("compare.c"::empty.string_literal(1) as (int8 *)) as (int8 *)) as (const uint8 *)), 0u64)`: `s… | `cargo run --release --bin click -- audit --claim mdtests/strcmp_content.md:42:9 mdtests/strcmp_content.md` |
| example `rbtree/rbtree-augmented` | sidecar `examples/rbtree/rbtree-augmented/rbtree_size_recompute_model.click` failed: rbtree-augmented/rbtree_size_recompute_model.click: verification budget exhausted inside tactic `implicit closer` in `rbtree-augmented/rbtree_size_recompute_model.click:56:5` exhausted its deterministic smart work … | `RUST_MIN_STACK=8388608 CLICK_EXAMPLE=rbtree/rbtree-augmented cargo test --test examples -- --exact example_projects` |
| example `rbtree/rbtree-erase` | sidecar `examples/rbtree/rbtree-erase/rbtree_erase_color_flips_red_all.click` failed: verification budget exhausted inside tactic `implicit closer` in `rbtree-erase/rbtree_erase_color_flips_red_all.click:1426:3` exhausted its deterministic smart work budget after 2000001 units (2000000 limit; state… | `RUST_MIN_STACK=8388608 CLICK_EXAMPLE=rbtree/rbtree-erase cargo test --test examples -- --exact example_projects` |
| mdtest `a_pointer_field_fact_is_not_carried_across_a_store_to_the_field.md` | expected failure containing ``close()` failed`, got ``57:3 (in probe)` tactic 3 (`loop`), `maintain` tactic 13: `have` failed for `n-&gt;right == saved` | `RUST_MIN_STACK=8388608 MDTEST_FILTER=a_pointer_field_fact_is_not_carried_across_a_store_to_the_field.md cargo test --test mdtests -- --exact mdtests` |
| mdtest `a_store_to_a_retained_child_read_is_not_framed.md` | expected failure containing ``close()` failed`, got ``44:3 (in probe)` tactic 3 (`loop`), `maintain` tactic 11: `have` failed for `n-&gt;right == at(statement(0).statement(4).entry, n-&gt;right)` | `RUST_MIN_STACK=8388608 MDTEST_FILTER=a_store_to_a_retained_child_read_is_not_framed.md cargo test --test mdtests -- --exact mdtests` |
| mdtest `loop_node_link_rejects_store_to_same_link.md` | expected failure containing `could not establish `sid-&gt;right == at(statement(1).statement(3).entry, sid-&gt;right)``, got ``25:3 (in rotate)` tactic 1 (`loop`), `maintain` tactic 15: `have` failed for `sid-&gt;right == at(statement(1).statement(3).entry, sid-&gt;right)` | `RUST_MIN_STACK=8388608 MDTEST_FILTER=loop_node_link_rejects_store_to_same_link.md cargo test --test mdtests -- --exact mdtests` |
| mdtest `rb_first_rejects_wrong_frame_parent.md` | expected failure containing `fold requires the instance body facts for the proposed fields`, got `verification budget exhausted inside tactic `implicit closer` in `364:3` exhausted its deterministic smart work budget after 2000001 units (2000000 limit; statement 6, source tactic 28) | `RUST_MIN_STACK=8388608 MDTEST_FILTER=rb_first_rejects_wrong_frame_parent.md cargo test --test mdtests -- --exact mdtests` |
| mdtest `rb_replace_node_with_children.md` | expected pass, but failed: `118:3 (in rb_replace_node)` tactic 104: `have` failed for `new-&gt;rb_right-&gt;__rb_parent_color == at(statement(4).entry, new-&gt;rb_right-&gt;__rb_parent_color)`: `118:3 (in rb_replace_node)` proof step tactic 104 &gt; have body tactic 1: `rewrite` equality does not occur in the cur… | `RUST_MIN_STACK=8388608 MDTEST_FILTER=rb_replace_node_with_children.md cargo test --test mdtests -- --exact mdtests` |
| test `click-verifier program_tests::linux_rbtree::linux_rbtree_locked_contracts_verify_offline` | offline pinned rbtree verification finishes: Any { .. } | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=program_tests::linux_rbtree::linux_rbtree_locked_contracts_verify_offline)'` |
| test `click-verifier surface::proof::smart_closures::signed_intervals::tests::signed_interval_operations_expand_and_replay_without_certificates` | ["defined(-a)"] | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::proof::smart_closures::signed_intervals::tests::signed_interval_operations_expand_and_replay_without_certificates)'` |
| test `click-verifier surface::tests::expansion_tests::replacement_with_children_preserves_pointer_values_across_stores` | the original replacement must cold verify after expansion: "`118:3 (in rb_replace_node)` tactic 104: `have` failed for `new-&gt;rb_right-&gt;__rb_parent_color == at(statement(4).entry, new-&gt;rb_right-&gt;__rb_parent_color)`: `118:3 (in rb_replace_node)` proof step tactic 104 &gt; have body tactic 1: `rewrite` e… | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::tests::expansion_tests::replacement_with_children_preserves_pointer_values_across_stores)'` |
| test `click-verifier surface::tests::scaling_tests::owned_parameter_field_store_work_is_flat` | a call visited unrelated owned objects: [(false, 4, 4505), (false, 16, 4507), (false, 32, 4509), (true, 4, 4620), (true, 16, 4631), (true, 32, 4631), (false, 4, 7005), (false, 16, 7011), (false, 32, 7015), (true, 4, 7101), (true, 16, 7133), (true, 32, 7135)] | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::tests::scaling_tests::owned_parameter_field_store_work_is_flat)'` |
| test `click-verifier surface::tests::tactic_tests::statement_steps::scaling_tests::named_fold_obligation_source_selects_only_its_arm` | [519, 1073, 3603, 15527] | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::tests::tactic_tests::statement_steps::scaling_tests::named_fold_obligation_source_selects_only_its_arm)'` |
| test `clicklang::examples rbtree_erase_color_flips_red_all_requires_left_detached_child_link` | unexpected refusal: verification budget exhausted inside tactic `implicit closer` in `rbtree-erase/rbtree_erase_color_flips_red_all.click:1426:3` exhausted its deterministic smart work budget after 2000001 units (2000000 limit; statement 76, source tactic 883) | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test examples -E 'test(=rbtree_erase_color_flips_red_all_requires_left_detached_child_link)'` |
| test `clicklang::examples rbtree_erase_color_flips_red_all_requires_left_inner_parent_link` | unexpected refusal: verification budget exhausted inside tactic `implicit closer` in `rbtree-erase/rbtree_erase_color_flips_red_all.click:1426:3` exhausted its deterministic smart work budget after 2000001 units (2000000 limit; statement 76, source tactic 883) | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test examples -E 'test(=rbtree_erase_color_flips_red_all_requires_left_inner_parent_link)'` |
| test `clicklang::examples rbtree_erase_color_general_flips_outer_left_requires_parent_child_link` | unexpected refusal: verification budget exhausted inside tactic `implicit closer` in `rbtree-erase/rbtree_erase_color_flips_red_all.click:1426:3` exhausted its deterministic smart work budget after 2000001 units (2000000 limit; statement 76, source tactic 883) | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test examples -E 'test(=rbtree_erase_color_general_flips_outer_left_requires_parent_child_link)'` |
| test `clicklang::examples rbtree_erase_color_general_flips_red_exit_left_requires_parent_link` | unexpected refusal: verification budget exhausted inside tactic `implicit closer` in `rbtree-erase/rbtree_erase_color_flips_red_all.click:1426:3` exhausted its deterministic smart work budget after 2000001 units (2000000 limit; statement 76, source tactic 883) | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test examples -E 'test(=rbtree_erase_color_general_flips_red_exit_left_requires_parent_link)'` |
| test `clicklang::examples rbtree_erase_color_general_flips_red_exit_left_requires_sibling_link` | unexpected refusal: verification budget exhausted inside tactic `implicit closer` in `rbtree-erase/rbtree_erase_color_flips_red_all.click:1426:3` exhausted its deterministic smart work budget after 2000001 units (2000000 limit; statement 76, source tactic 883) | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test examples -E 'test(=rbtree_erase_color_general_flips_red_exit_left_requires_sibling_link)'` |
| test `clicklang::examples rbtree_erase_color_general_inner_left_requires_attached_old_sibling` | unexpected refusal: verification budget exhausted inside tactic `implicit closer` in `rbtree-erase/rbtree_erase_color_flips_red_all.click:1426:3` exhausted its deterministic smart work budget after 2000001 units (2000000 limit; statement 76, source tactic 883) | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test examples -E 'test(=rbtree_erase_color_general_inner_left_requires_attached_old_sibling)'` |
| test `clicklang::examples rbtree_erase_color_general_inner_left_requires_detached_inner_child` | unexpected refusal: verification budget exhausted inside tactic `implicit closer` in `rbtree-erase/rbtree_erase_color_flips_red_all.click:1426:3` exhausted its deterministic smart work budget after 2000001 units (2000000 limit; statement 76, source tactic 883) | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test examples -E 'test(=rbtree_erase_color_general_inner_left_requires_detached_inner_child)'` |
| test `clicklang::examples rbtree_erase_color_general_outer_left_requires_sibling_child_link` | unexpected refusal: verification budget exhausted inside tactic `implicit closer` in `rbtree-erase/rbtree_erase_color_flips_red_all.click:1426:3` exhausted its deterministic smart work budget after 2000001 units (2000000 limit; statement 76, source tactic 883) | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test examples -E 'test(=rbtree_erase_color_general_outer_left_requires_sibling_child_link)'` |
| test `clicklang::examples rbtree_erase_color_general_outer_nonempty_left_requires_near_link` | unexpected refusal: verification budget exhausted inside tactic `implicit closer` in `rbtree-erase/rbtree_erase_color_flips_red_all.click:1426:3` exhausted its deterministic smart work budget after 2000001 units (2000000 limit; statement 76, source tactic 883) | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test examples -E 'test(=rbtree_erase_color_general_outer_nonempty_left_requires_near_link)'` |
| test `clicklang::examples rbtree_erase_color_general_red_sibling_left_requires_sibling_link` | unexpected refusal: verification budget exhausted inside tactic `implicit closer` in `rbtree-erase/rbtree_erase_color_flips_red_all.click:1426:3` exhausted its deterministic smart work budget after 2000001 units (2000000 limit; statement 76, source tactic 883) | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test examples -E 'test(=rbtree_erase_color_general_red_sibling_left_requires_sibling_link)'` |
| test `clicklang::examples rbtree_erase_color_general_red_sibling_outer_left_requires_second_parent_link` | unexpected refusal: verification budget exhausted inside tactic `implicit closer` in `rbtree-erase/rbtree_erase_color_flips_red_all.click:1426:3` exhausted its deterministic smart work budget after 2000001 units (2000000 limit; statement 76, source tactic 883) | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test examples -E 'test(=rbtree_erase_color_general_red_sibling_outer_left_requires_second_parent_link)'` |
| test `clicklang::rust_import adler2_helpers::charon_adler2_general_compute_tools_recheck_original_contract` | ["audit", "expansion", "--claim", "/tmp/click-rust-fixture-part-27764-0/design/adler32/project/adler2/borrow.click:913:7"]: stdout: INVENTORY | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test rust_import -E 'test(=adler2_helpers::charon_adler2_general_compute_tools_recheck_original_contract)'` |

## Failures sharing a diagnostic

- 11 × unexpected refusal: verification budget exhausted inside tactic `…` in `…` exhausted its deterministic smart work budget: `clicklang::examples rbtree_erase_color_flips_red_all_requires_left_detached_child_link`, `clicklang::examples rbtree_erase_color_flips_red_all_requires_left_inner_parent_link`, `clicklang::examples rbtree_erase_color_general_flips_outer_left_requires_parent_child_link`, `clicklang::examples rbtree_erase_color_general_flips_red_exit_left_requires_parent_link`, `clicklang::examples rbtree_erase_color_general_flips_red_exit_left_requires_sibling_link`, `clicklang::examples rbtree_erase_color_general_inner_left_requires_attached_old_sibling`, `clicklang::examples rbtree_erase_color_general_inner_left_requires_detached_inner_child`, `clicklang::examples rbtree_erase_color_general_outer_left_requires_sibling_child_link`, `clicklang::examples rbtree_erase_color_general_outer_nonempty_left_requires_near_link`, `clicklang::examples rbtree_erase_color_general_red_sibling_left_requires_sibling_link`, `clicklang::examples rbtree_erase_color_general_red_sibling_outer_left_requires_second_parent_link`

## Persisting failures

| Check | First line | Reproduce |
|---|---|---|
| test `clicklang::documentation local_markdown_links_resolve` | broken local links: /home/runner/work/click/click/docs/internals/kernel.md: local link ../../design/kernel-types.md escapes docs/ and won't be published | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test documentation -E 'test(=local_markdown_links_resolve)'` |

## Fixed since the previous night

- `audit:examples/arena/arena_cells.click:2374:9`
- `audit:examples/arena/arena_cells.click:3184:5`
- `audit:examples/arena/arena_cells.click:5692:5`
- `audit:examples/integer-languages/c/c.click:157:38`
- `audit:examples/integer-languages/c/c.click:166:43`
- `audit:examples/integer-languages/cpp/cpp.click:126:38`
- `audit:examples/integer-languages/cpp/cpp.click:135:43`
- `audit:examples/multifile-registry/registry.click:22:5`
- `audit:examples/perpetual-service/perpetual_service.click:57:13`
- `audit:examples/rbtree/rbtree-augmented/rbtree_size_change_child.click:67:68`
- `audit:mdtests/a_static_array_read_is_spelled_by_its_element.md:51:5`
- `audit:mdtests/an_if_form_fact_survives_a_disjoint_store.md`
- `audit:mdtests/an_operator_value_is_named_by_its_operator.md:26:13`
- `audit:mdtests/arena_prefix_free_reads_region_arena.md:81:5`
- `audit:mdtests/bubble_pass3_max_suffix.md`
- `audit:mdtests/c_contract_executes_status_nested.md`
- `audit:mdtests/c_owned_pointer_resource_modular_loop.md:72:13`
- `audit:mdtests/cpp_class_object_state_named_in_a_proof.md`
- `audit:mdtests/cpp_generic_class_state_in_a_resource.md`
- `audit:mdtests/cpp_generic_resource_checked_once.md`
- `audit:mdtests/cpp_generic_stack_is_a_container.md`
- `audit:mdtests/dereferenced_reads_across_writes.md`
- `audit:mdtests/if_and_cases_in_a_threw_arm.md:64:31`
- `audit:mdtests/indexed_reads_across_multi_write_calls.md`
- `audit:mdtests/indexed_reads_across_two_stores.md`
- `audit:mdtests/indexed_reads_in_wrapped_expressions.md`
- `audit:mdtests/int64_read_survives_store_and_resource_call.md`
- `audit:mdtests/logical_arm_finish.md:28:42`
- `audit:mdtests/loop_body_proof_match_ensuring_inside_a_proof_if.md:59:23`
- `audit:mdtests/loop_body_proof_match_shared_continuation.md:57:23`
- `audit:mdtests/loop_decreases_reads_a_field_the_body_writes.md:33:23`
- `audit:mdtests/loop_frame_keeps_a_two_hop_map_beside_a_written_array.md:51:81`
- `audit:mdtests/loop_preserve_if_reads_match_binding.md:44:23`
- `audit:mdtests/maintenance_join_at_body_end.md:18:5`
- `audit:mdtests/partial_join_false_from_apply.md:21:52`
- `audit:mdtests/partial_join_return_bare_close.md:25:23`
- `audit:mdtests/partial_join_return_resource_refutation.md:35:23`
- `audit:mdtests/preserve_a_scalar_field_beside_a_written_array_cell.md:77:23`
- `audit:mdtests/refuted_implication_after_stack_pop.md`
- `audit:mdtests/resource_unfold_binds_scalar_field.md:67:23`
- `audit:mdtests/resource_unfold_reads_the_opened_field.md:51:23`
- `audit:mdtests/retained_loop_metadata_transport_crosses_a_separated_store.md:50:23`
- `audit:mdtests/return_fold_retains_readable_ranges_after_store.md:125:5`
- `audit:mdtests/return_fold_retains_transported_facts.md:101:5`
- `audit:mdtests/return_join_with_nested_splits_and_alias.md:18:42`
- `audit:mdtests/reveal_in_a_return_if_keeps_the_join.md:16:24`
- `audit:mdtests/solve_frames_a_read_across_a_separate_store.md:47:13`
- `audit:mdtests/solve_plans_a_narrow_comparison_through_its_operation_identity.md`
- `audit:mdtests/solve_proves_element_addresses_distinct_at_each_index_type.md`
- `audit:mdtests/solve_proves_element_addresses_distinct_from_their_indices.md`
- `audit:mdtests/uint64_read_survives_store_and_resource_call.md`
- `integration:cjson`
- `mdtest:a_script_that_stops_after_a_call_reports_the_remaining_goal.md`
- `mdtest:an_if_form_fact_survives_a_disjoint_store.md`
- `mdtest:arithmetic_one_sided_premise_still_needs_the_operand_bound.md`
- `mdtest:bubble_pass3_max_suffix.md`
- `mdtest:c_contract_executes_status_nested.md`
- `mdtest:cpp_class_object_state_named_in_a_proof.md`
- `mdtest:cpp_generic_class_state_in_a_resource.md`
- `mdtest:cpp_generic_pop_on_empty_is_refused.md`
- `mdtest:cpp_generic_resource_checked_once.md`
- `mdtest:cpp_generic_stack_is_a_container.md`
- `mdtest:cpp_stack_pop_cannot_keep_its_list.md`
- `mdtest:dereferenced_reads_across_writes.md`
- `mdtest:indexed_reads_across_multi_write_calls.md`
- `mdtest:indexed_reads_across_two_stores.md`
- `mdtest:indexed_reads_in_wrapped_expressions.md`
- `mdtest:int64_read_survives_store_and_resource_call.md`
- `mdtest:named_contract_value_parameter_contract_refinement_theorem_rejects_another_value.md`
- `mdtest:named_contract_value_parameter_refinement_theorem_rejects_another_value.md`
- `mdtest:refuted_implication_after_stack_pop.md`
- `mdtest:solve_plans_a_narrow_comparison_through_its_operation_identity.md`
- `mdtest:solve_proves_element_addresses_distinct_at_each_index_type.md`
- `mdtest:solve_proves_element_addresses_distinct_from_their_indices.md`
- `mdtest:tracing_a_nonlinear_bound_is_the_refused_goal.md`
- `mdtest:uint64_read_after_resource_call_rejects_changed_tag.md`
- `mdtest:uint64_read_survives_store_and_resource_call.md`
- `mdtest:unfold_fold_does_not_assume_nonnegative_cells.md`
- `mdtest:unfolded_last_cell_does_not_cross_a_later_store.md`
- `test:clicklang::bin/click audit::tests::an_unfold_bound_scalar_field_audits_every_site`
- `test:clicklang::bin/click audit::tests::generic_cpp_clause_proofs_stay_on_the_generic_method`
- `test:clicklang::bin/click tests::verify_names_the_goal_of_a_refused_statement`
- `test:clicklang::bitcoin_core_money_range axiomatic_const_element_span_subviews_verify`
- `test:clicklang::bitcoin_core_money_range axiomatic_span_byte_element_entries_verify`
- `test:clicklang::bitcoin_core_money_range axiomatic_span_dynamic_extent_requirement_is_proved_before_view_recovery`
- `test:clicklang::bitcoin_core_money_range axiomatic_span_subviews_and_byte_size_verify_for_other_elements`
- `test:clicklang::bitcoin_core_money_range pinned_aggregate_return_separates_destination_from_views`
- `test:clicklang::bitcoin_core_money_range pinned_bitcoin_read32_reader_certificate_retained`
- `test:clicklang::bitcoin_core_money_range pinned_bitcoin_read32_serialization_expands_all_bodies`
- `test:clicklang::cpp_import nested_source_fields_read_write_and_update_with_exact_authority_offline`
- `test:clicklang::examples pointer_history_repair_arena_replays`
- `test:clicklang::examples separation_history_repairs_expand_and_replay`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_proves_original_body`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_tools_recheck_original_contract`
- `test:clicklang::rust_import charon_generic_container_verifies_through_a_dyn_container`
- `test:clicklang::rust_import charon_generic_stack_verifies_once_for_every_type`
- `test:clicklang::rust_import charon_recursive_drop_frees_every_node`
- `test:clicklang::rust_import charon_recursive_drop_glue_needs_ownership_and_a_measure`
- `test:clicklang::rust_import charon_stack_transport_repairs_expand_and_replay`
- `test:clicklang::rust_import split_slices::charon_split_at_live_refresh_and_rejected_non_integer_pairs`

## Failing last night, not run tonight

- `clippy:clippy`
- `test:clicklang kernel::spec::shared_machine::tests::mixed_width_tests::mixed_arithmetic_matches_native_terms_and_domains`
- `test:clicklang kernel::spec::shared_machine::tests::shift_tests::program_shifts_match_native_terms_and_independently_typed_count_domains`
- `test:clicklang kernel::spec::shared_machine::tests::shift_tests::rust_shifts_match_native_terms_and_original_width_count_domains`
- `test:clicklang languages::c::linux_rbtree_tests::linux_rbtree_locked_contracts_verify_offline`
- `test:clicklang languages::rust::charon::split_slices_tests::charon_split_at_mut_writes_through_both_halves`
- `test:clicklang languages::rust::charon::split_slices_tests::charon_split_at_other_widths_prove_values`
- `test:clicklang surface::expansion::tests::ordinary_fold_cases_expand_and_replay_without_implicit_solving`
- `test:clicklang surface::proof::proof_object::tests::fixed_state_definedness_and_negated_premise_solves_keep_ordinary_proofs`
- `test:clicklang surface::proof::proof_object::tests::fixed_state_single_premise_arithmetic_solves_retain_indexed_theorem_steps`
- `test:clicklang surface::proof::proof_object::tests::selected_disjunction_solve_retains_checked_cases_and_scales`
- `test:clicklang surface::proof::proof_object::tests::surface_rewrite_retains_structural_successor_and_scales`
- `test:clicklang surface::proof::proof_object::tests::symbolic_arithmetic_definedness_retains_two_indexed_theorem_premises`
- `test:clicklang surface::proof::raise_lower_audit::tests::a_constructors_facts_name_the_return_destination`
- `test:clicklang surface::proof::raise_lower_audit::tests::a_parameter_named_result_raises_through_program`
- `test:clicklang surface::proof::raise_lower_audit::tests::rewritten_format_fields_and_output_lengths_round_trip`
- `test:clicklang surface::proof::selected_arithmetic::tests::solve_plans_a_product_identity_from_its_operand_ranges`
- `test:clicklang surface::proof::selected_arithmetic::tests::solve_proves_an_equality_operation_identity_once`
- `test:clicklang surface::proof::smart_closures::specialized::tests::polynomial_distribution_expands_into_ordinary_rewrites`
- `test:clicklang surface::tests::expansion_tests::aliased_element_viewability_expands_with_containment`
- `test:clicklang surface::tests::expansion_tests::an_unfold_bound_scalar_field_expands_and_reverifies`
- `test:clicklang surface::tests::expansion_tests::anchored_field_read_expands_through_store_preservation`
- `test:clicklang surface::tests::expansion_tests::boolean_returns_split_expansions_inside_a_written_proof_arm`
- `test:clicklang surface::tests::expansion_tests::bound_universal_bubble_pass3_max_suffix_has_no_outcome_fallbacks`
- `test:clicklang surface::tests::expansion_tests::bound_universal_outcome_retains_instantiation_and_transport`
- `test:clicklang surface::tests::expansion_tests::branch_interface_service_solve_expands_and_rechecks`
- `test:clicklang surface::tests::expansion_tests::cases_obligation_expands_before_execution_arms`
- `test:clicklang surface::tests::expansion_tests::compact_store_proof_repairs_expand_and_replay`
- `test:clicklang surface::tests::expansion_tests::cpp_generic_field_reads_through_an_object_field_expand_and_replay`
- `test:clicklang surface::tests::expansion_tests::cpp_reference_cell_preservation_expands_and_replays`
- `test:clicklang surface::tests::expansion_tests::deduce_certifies_unchanged_prefix_after_indexed_store`
- `test:clicklang surface::tests::expansion_tests::deduce_retains_one_plus_operand_specific_certificates`
- `test:clicklang surface::tests::expansion_tests::deduce_retains_symbolic_add_definedness_theorem`
- `test:clicklang surface::tests::expansion_tests::dereferenced_reads_expand_through_recorded_footprints`
- `test:clicklang surface::tests::expansion_tests::element_address_disequality_expands_and_replays`
- `test:clicklang surface::tests::expansion_tests::element_address_disequality_variants_expand_and_replay`
- `test:clicklang surface::tests::expansion_tests::expansion_keeps_the_read_through_an_initializer_call_argument`
- `test:clicklang surface::tests::expansion_tests::guarded_invariant_member_expands_to_the_member_the_measure_cites`
- `test:clicklang surface::tests::expansion_tests::indexed_left_shift_comparison_expands_with_preservation`
- `test:clicklang surface::tests::expansion_tests::indexed_reads_across_calls_expand_through_the_complete_write_footprint`
- `test:clicklang surface::tests::expansion_tests::indexed_reads_across_two_stores_expand_through_both_footprints`
- `test:clicklang surface::tests::expansion_tests::indexed_reads_in_expressions_expand_through_distinct_store_preservation`
- `test:clicklang surface::tests::expansion_tests::indexed_reads_in_wrapped_expressions_expand_through_store_preservation`
- `test:clicklang surface::tests::expansion_tests::masked_64_bit_field_expands_through_explicit_store_preservation`
- `test:clicklang surface::tests::expansion_tests::named_open_replays_its_closing_facts_on_both_returns`
- `test:clicklang surface::tests::expansion_tests::nested_callback_status_cases_verify`
- `test:clicklang surface::tests::expansion_tests::nested_callback_status_closer_cases_expand_and_reverify`
- `test:clicklang surface::tests::expansion_tests::nested_callback_status_item_branch_cases_expand_and_reverify`
- `test:clicklang surface::tests::expansion_tests::nested_callback_status_item_zero_cases_expand_and_reverify`
- `test:clicklang surface::tests::expansion_tests::opened_field_replays_with_ordinary_preservation`
- `test:clicklang surface::tests::expansion_tests::original_arena_free_expands_and_rechecks_without_implicit_search`
- `test:clicklang surface::tests::expansion_tests::original_arena_write_expands_without_transport_and_rechecks`
- `test:clicklang surface::tests::expansion_tests::ranked_search_applies_point_update_with_a_saved_array`
- `test:clicklang surface::tests::expansion_tests::retained_int32_addition_expands_with_ordinary_bounds`
- `test:clicklang surface::tests::expansion_tests::retained_loop_metadata_transport_expands_and_rechecks`
- `test:clicklang surface::tests::expansion_tests::saved_memory_descriptors_expand_and_replay`
- `test:clicklang surface::tests::expansion_tests::short_circuit_return_expands_after_an_early_return`
- `test:clicklang surface::tests::expansion_tests::store_ownership_frame_repairs_expand_without_search`
- `test:clicklang surface::tests::expansion_tests::struct_pointer_field_scalar_read_expansion_keeps_its_width`
- `test:clicklang surface::tests::expansion_tests::throwing_call_forks_expand_and_reverify_in_every_position`
- `test:clicklang surface::tests::expansion_tests::two_hop_loop_frame_expands_and_cold_replays`
- `test:clicklang surface::tests::loop_tests::explicit_invariant_body_quantified_bubble_census`
- `test:clicklang surface::tests::preservation::cell_source_removal_repairs_expand_and_replay_without_implicit_search`
- `test:clicklang surface::tests::preservation::loop_ownership_preservation_migrations_expand_and_replay`
- `test:clicklang surface::tests::preservation::resource_scope_preservation_migrations_expand_and_replay`
- `test:clicklang surface::tests::scaling_tests::region_byte_views_type_from_their_own_region`
- `test:clicklang surface::tests::scaling_tests::stores_beside_many_owned_64_bit_blocks_scale_near_linearly`
- `test:clicklang surface::tests::scaling_tests::stores_beside_many_owned_ranges_scale_near_linearly`
- `test:clicklang surface::tests::scaling_tests::stores_beside_many_owned_size_t_ranges_scale_near_linearly`
- `test:clicklang surface::tests::width_uniformity::width_families_close_at_int16`
- `test:clicklang surface::tests::width_uniformity::width_families_close_at_int8`
- `test:clicklang surface::tests::width_uniformity::width_families_close_at_uint16`
- `test:clicklang surface::tests::width_uniformity::width_families_close_at_uint8`

## Lowering audits

Fact-stability `differs` and `paths` fail the night; the raise/lower counts are tracked, and a rise in any outcome but `same` is flagged.

| Audit | Outcome | Tonight | Previous | Change |
|---|---|---|---|---|
| fact-stability | `failing` | 0 | 0 | +0 |
| fact-stability | `checked` | 1046434 | 1041711 | +4723 |
| fact-stability | `tracked` | 512 | 512 | +0 |
| fact-stability | `unexpected` | 3 | 17 | -14 |
| fact-stability | `read-resolved` | 1 | 1 | +0 |
| fact-stability | `refused` | 512 | 512 | +0 |
| raise-lower | `failing` | 74 | 85 | -11 |
| raise-lower | `checked` | 167301 | 167208 | +93 |
| raise-lower | `tracked` | 0 | 0 | +0 |
| raise-lower | `unexpected` | 5 | 17 | -12 |
| raise-lower | `differs` | 61 | 69 | -8 |
| raise-lower | `same` | 167235 | 167131 | +104 |
| raise-lower | `unlowered` | 1 | 4 | -3 |
| raise-lower | `unraised` | 12 | 12 | +0 |

## Audits

- fact-stability: **0 failing** of 1046434 checked (+0 since the previous night); 512 tracked; 3 containers did not verify as expected
- raise-lower: **74 failing** of 167301 checked (-11 since the previous night); 0 tracked; 5 containers did not verify as expected

Every failure, with its first night and the command that reproduces it, is in `failures.tsv` beside this report (`git show FETCH_HEAD:failures.tsv`).

### New tonight

| Id | Audit | Outcome | Kind | Container | Claim or site | Fact | Reproduce |
|---|---|---|---|---|---|---|---|
| `1ae3bb5e8cd0` | expansion | `failed` | `site` | `mdtests/partial_join_return_bare_close.md` | `mdtests/partial_join_return_bare_close.md:62:31` | `expansion: proof expansion is unavailable for `by_match`: distinct certified paths have no surface branch condition` | `cargo run --release --bin click -- audit --claim mdtests/partial_join_return_bare_close.md:62:31 mdtests/partial_join_return_bare_close.md` |
| `4b783933df1a` | expansion | `failed` | `site` | `examples/rbtree/rbtree-augmented/rbtree_size_recompute_model.click` | `examples/rbtree/rbtree-augmented/rbtree_size_recompute_model.click` | `rbtree-augmented/rbtree_size_recompute_model.click: verification budget exhausted inside tactic `implicit closer` in `rbtree-augmented/rbtree_size_recompute_model.click:56:5` exhausted its deterministic smart work budget after 2000001 units (2000000 limit; statement 0, source tactic 94)` | `cargo run --release --bin click -- audit examples/rbtree/rbtree-augmented/rbtree_size_recompute_model.click` |
| `5685497e2050` | expansion | `failed` | `site` | `mdtests/model_payload_null_pointer.md` | `mdtests/model_payload_null_pointer.md` | `the verification-session thread stopped during verification-session initialization` | `cargo run --release --bin click -- audit mdtests/model_payload_null_pointer.md` |
| `6fc5a2e46cbf` | expansion | `failed` | `site` | `mdtests/strcmp_content.md` | `mdtests/strcmp_content.md:42:9` | `retained replay: `strcmp_content.md:38:3 (in empty)` tactic 1: `have` failed for `click::bytes::same_content(((("compare.c"::empty.string_literal(0) as (int8 *)) as (int8 *)) as (const uint8 *)), 0u64, ((("compare.c"::empty.string_literal(1) as (int8 *)) as (int8 *)) as (const uint8 *)), 0u64)`: `s…` | `cargo run --release --bin click -- audit --claim mdtests/strcmp_content.md:42:9 mdtests/strcmp_content.md` |
| `95d4af9a9483` | expansion | `failed` | `site` | `mdtests/rewrite_pointer_null_into_an_address.md` | `mdtests/rewrite_pointer_null_into_an_address.md:72:17` | `retained replay: the verification-session thread stopped during rewritten-sidecar verification` | `cargo run --release --bin click -- audit --claim mdtests/rewrite_pointer_null_into_an_address.md:72:17 mdtests/rewrite_pointer_null_into_an_address.md` |
| `9743986c982f` | expansion | `failed` | `site` | `examples/rbtree/rbtree-erase/rbtree_erase_color_flips_red_all.click` | `examples/rbtree/rbtree-erase/rbtree_erase_color_flips_red_all.click` | `verification budget exhausted inside tactic `implicit closer` in `rbtree-erase/rbtree_erase_color_flips_red_all.click:1426:3` exhausted its deterministic smart work budget after 2000001 units (2000000 limit; statement 76, source tactic 883)` | `cargo run --release --bin click -- audit examples/rbtree/rbtree-erase/rbtree_erase_color_flips_red_all.click` |
| `cb94788abe43` | expansion | `failed` | `site` | `mdtests/cpp_class_template_const_overloads.md` | `mdtests/cpp_class_template_const_overloads.md:56:1` | `retained replay: `cpp_class_template_const_overloads.md:56:3 (in pick)` proof step tactic 2: `requires separate(memory((&counted)[0..4]), memory((&plain)[0..4]))` matches no obligation this step leaves open: it does not require it; it leaves open `counted.reads < 1000u64`, `aligned(&counted, 8)`, `…` | `cargo run --release --bin click -- audit --claim mdtests/cpp_class_template_const_overloads.md:56:1 mdtests/cpp_class_template_const_overloads.md` |
| `d3d70d228c37` | expansion | `failed` | `site` | `mdtests/solve_drops_a_conjunct_of_a_guarded_memset_postcondition.md` | `mdtests/solve_drops_a_conjunct_of_a_guarded_memset_postcondition.md:28:1` | `retained replay: `solve_drops_a_conjunct_of_a_guarded_memset_postcondition.md:28:3 (in fill)` tactic 2: `have` failed for `click::bytes::all_equal(dst, 0u64, 4u64, 7u8)`: `solve_drops_a_conjunct_of_a_guarded_memset_postcondition.md:28:3 (in fill)` proof step tactic 2 > have body tactic 2 > have bod…` | `cargo run --release --bin click -- audit --claim mdtests/solve_drops_a_conjunct_of_a_guarded_memset_postcondition.md:28:1 mdtests/solve_drops_a_conjunct_of_a_guarded_memset_postcondition.md` |
| `e5bbb60799a4` | expansion | `failed` | `site` | `mdtests/rb_replace_node_with_children.md` | `mdtests/rb_replace_node_with_children.md` | ``rb_replace_node_with_children.md:240:3 (in rb_replace_node)` tactic 104: `have` failed for `new->rb_right->__rb_parent_color == at(statement(4).entry, new->rb_right->__rb_parent_color)`: `rb_replace_node_with_children.md:240:3 (in rb_replace_node)` proof step tactic 104 > have body tactic 1: `rewr…` | `cargo run --release --bin click -- audit mdtests/rb_replace_node_with_children.md` |

### By shape

| Audit | Outcome | Kind | Failures | New | Example | Reproduce the example |
|---|---|---|---|---|---|---|
| raise-lower | `differs` | `ResourceSeparate` | 40 | 0 | `mdtests/a_store_to_a_retained_child_read_is_not_framed.md`: `separate(memory(p[0..8]), memory(n->right))` | `click audit raise-lower --claim a_store_to_a_retained_child_read_is_not_framed.md:76:3 mdtests/a_store_to_a_retained_child_read_is_not_framed.md` |
| raise-lower | `differs` | `ResourceContains` | 12 | 0 | `mdtests/a_store_to_a_retained_child_read_is_not_framed.md`: `contains(memory(n->right), memory(n->left))` | `click audit raise-lower --claim a_store_to_a_retained_child_read_is_not_framed.md:76:3 mdtests/a_store_to_a_retained_child_read_is_not_framed.md` |
| expansion | `failed` | `site` | 9 | 9 | `examples/rbtree/rbtree-augmented/rbtree_size_recompute_model.click`: `rbtree-augmented/rbtree_size_recompute_model.click: verification budget exhausted inside tactic `implicit closer` in `rbtree-augmented/rbtree_size_recompute_model.click:56:5` exhausted its deterministic smart work budget after 2000001 units (2000000 limit; statement 0, source tactic 94)` | `cargo run --release --bin click -- audit examples/rbtree/rbtree-augmented/rbtree_size_recompute_model.click` |
| raise-lower | `unraised` | `condition:IntegerEqual` | 5 | 0 | `examples/rust-parse-u32/parse.click`: `to_integer(sum) == to_integer(value) * 10 + (to_integer(at(statement(4).statement(1).call(__rust_q_I2_u8_I14_is_ascii_digit, 0).entry, bytes[i])) - 48)` | `click audit raise-lower --claim parse.click:106:3 examples/rust-parse-u32/parse.click` |
| raise-lower | `differs` | `condition:IntegerEqual` | 4 | 0 | `mdtests/fold_reading_a_viewed_array_is_nonnegative_over_its_own_range.md`: `unmarked(old(v), lo, hi) == unmarked(old(v), lo, 1073741822) + to_integer(if old(v[1073741822]) == 0 { 1 } else { 0 })` | `click audit raise-lower --claim fold_reading_a_viewed_array_is_nonnegative_over_its_own_range.md:36:5 mdtests/fold_reading_a_viewed_array_is_nonnegative_over_its_own_range.md` |
| raise-lower | `differs` | `condition:Compare(int32 ==)` | 2 | 0 | `examples/rbtree/rbtree-erase/rbtree_refold_to_root.click`: `rb_parent_consistent(match up_model { Top => RbTree::Node(identity, grandparent, color, sibling_model, t.model), Left(_, _, k, k1, k2) => plug(k2, RbTree::Node(<pointer A>, <pointer B>, k, RbTree::Node(identity, grandparent, color, sibling_model, t.model), k1)), Right(_, _, k, k1, k2) => plug(k2, Rb` | `click audit raise-lower --claim rbtree-erase/rbtree_refold_to_root.click:14:3 examples/rbtree/rbtree-erase/rbtree_refold_to_root.click` |
| raise-lower | `unraised` | `and/condition:Compare(uint8 <=)` | 2 | 0 | `examples/rust-parse-u32/parse.click`: `48 <= at(statement(4).statement(0).exit, bytes[i]) and at(statement(4).statement(0).exit, bytes[i]) <= 57` | `click audit raise-lower --claim parse.click:106:3 examples/rust-parse-u32/parse.click` |
| raise-lower | `unraised` | `condition:Compare(uint8 ==)` | 2 | 0 | `examples/rust-parse-u32/parse.click`: `b == at(statement(4).statement(0).exit, bytes[i])` | `click audit raise-lower --claim parse.click:106:3 examples/rust-parse-u32/parse.click` |
| raise-lower | `differs` | `condition:Compare(int16 ==)` | 1 | 0 | `mdtests/narrow_specification_arithmetic_is_the_operator_at_its_type.md`: `(~(a as int32) & b as int32) as int16 == (~a & b)` | `click audit raise-lower --claim narrow_specification_arithmetic_is_the_operator_at_its_type.md:38:5 mdtests/narrow_specification_arithmetic_is_the_operator_at_its_type.md` |
| raise-lower | `differs` | `condition:Compare(uint16 ==)` | 1 | 0 | `mdtests/narrow_specification_arithmetic_is_the_operator_at_its_type.md`: `(a as int32 ^ b as int32) as uint16 == (a ^ b)` | `click audit raise-lower --claim narrow_specification_arithmetic_is_the_operator_at_its_type.md:33:5 mdtests/narrow_specification_arithmetic_is_the_operator_at_its_type.md` |
| raise-lower | `differs` | `equal:algebraic` | 1 | 0 | `examples/rust-parse-u32/parse.click`: `<unnamed A> == click::rust::u32::checked_add(product, (b - 48 as u32))` | `click audit raise-lower --claim parse.click:106:3 examples/rust-parse-u32/parse.click` |
| raise-lower | `unlowered` | `condition:Compare(int32 ==)` | 1 | 0 | `mdtests/a_typed_load_argument_infers_a_generic_type_parameter.md`: `pick::<int32>(old(p[0]), old(p[0])) == pick::<int32>(old(p[0]), old(p[0]))` | `click audit raise-lower --claim a_typed_load_argument_infers_a_generic_type_parameter.md:23:5 mdtests/a_typed_load_argument_infers_a_generic_type_parameter.md` |
| raise-lower | `unraised` | `and/implies/and/condition:Compare(uint8 <=)` | 1 | 0 | `examples/rust-parse-u32/parse.click`: `(click::bytes::ascii_digit(at(statement(4).statement(0).exit, bytes[i])) implies 48 <= at(statement(4).statement(0).exit, bytes[i]) and at(statement(4).statement(0).exit, bytes[i]) <= 57) and (48 <= at(statement(4).statement(0).exit, bytes[i]) and at(statement(4).statement(0).exit, bytes[i]) <= 57 i` | `click audit raise-lower --claim parse.click:106:3 examples/rust-parse-u32/parse.click` |
| raise-lower | `unraised` | `condition:Compare(uint8 <=)` | 1 | 0 | `examples/rust-parse-u32/parse.click`: `48 <= at(statement(4).statement(0).exit, bytes[i])` | `click audit raise-lower --claim parse.click:106:3 examples/rust-parse-u32/parse.click` |
| raise-lower | `unraised` | `predicate` | 1 | 0 | `examples/rust-parse-u32/parse.click`: `click::bytes::ascii_digit(at(statement(4).statement(0).exit, bytes[i]))` | `click audit raise-lower --claim parse.click:106:3 examples/rust-parse-u32/parse.click` |

## Slowest checks

| Check | Time |
|---|---|
| `test:click-verifier surface::tests::execution_tests::every_mdtest_names_each_read_once` | 4592.4s |
| `test:clicklang::compiler_import pinned_zlib_incremental_c_matches_checked_shared_specification_offline` | 2830.1s |
| `test:clicklang::compiler_import pinned_zlib_canonical_seed_matches_checked_shared_specification_offline` | 2486.8s |
| `test:clicklang::compiler_import pinned_zlib_full_stream_matches_checked_shared_specification_offline` | 2403.2s |
| `test:clicklang::compiler_import pinned_zlib_stream_matches_checked_shared_specification_offline` | 2075.9s |
| `test:clicklang::rust_import adler2_helpers::adler32_prepared_demonstration_verifies_offline` | 1765.8s |
| `test:clicklang::compiler_import pinned_zlib_canonical_seed_lemmas_have_checked_bodies` | 1434.6s |
| `test:clicklang::compiler_import pinned_zlib_full_stream_lemmas_have_checked_bodies` | 1357.0s |
| `test:clicklang::compiler_import pinned_zlib_nmax_batch_matches_checked_shared_specification_offline` | 1267.5s |
| `example:rbtree/rbtree-augmented` | 1220.1s |
| `test:clicklang::compiler_import pinned_zlib_seeded_batch_lemmas_have_checked_bodies` | 1209.1s |
| `test:clicklang::compiler_import pinned_zlib_repeated_blocks_match_checked_shared_specification_offline` | 1149.8s |
| `test:clicklang::rust_import adler2_helpers::charon_adler2_general_compute_tools_recheck_original_contract` | 1145.2s |
| `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_tools_recheck_original_contract` | 962.7s |
| `test:clicklang::compiler_import pinned_zlib_sixteen_block_matches_checked_shared_specification_offline` | 928.1s |

