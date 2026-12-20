# Nightly 2026-12-20 at 8eaf78d9e102

Run: https://github.com/clicklang/click/actions/runs/50622696373
**31 failing**: 31 new, 0 persisting; 56 fixed since cb11f7db2845

**Lowering audits rose:** raise-lower `unraised` 11 → 12

| Job or phase | Result | Time |
|---|---|---|
| job `slow-tests` | failure | |
| job `expansion-audit` | failure | |
| job `raise-lower-audit` | success | |
| job `fact-stability-audit` | success | |
| job `integrations` | success | |
| `expansion` | exit 1 | 43m57s |
| `fact-stability` | passed | 4m22s |
| `raise-lower` | passed | 3m17s |
| `clippy` | passed | 3m36s |
| `tests-1/3` | exit 100 | 43m37s |
| `fixtures` | passed | 5m44s |
| `tests-2/3` | exit 100 | 35m35s |
| `tests-3/3` | exit 100 | 40m20s |

## New failures

| Check | First line | Reproduce |
|---|---|---|
| audit `mdtests/a_refuted_match_arm_bridge_at_function_exit_is_checked.md:27:5` | cold replay: `a_refuted_match_arm_bridge_at_function_exit_is_checked.md:26:3 (in id)`: checked-only verification forbids implicit tail; write its proof steps explicitly | `cargo run --release --bin click -- audit --claim mdtests/a_refuted_match_arm_bridge_at_function_exit_is_checked.md:27:5 mdtests/a_refuted_match_arm_bridge_at_function_exit_is_checked.md` |
| audit `mdtests/a_refuted_match_arm_bridge_at_function_exit_uses_propagated_false.md:25:5` | cold replay: `a_refuted_match_arm_bridge_at_function_exit_uses_propagated_false.md:24:3 (in id)`: checked-only verification forbids implicit tail; write its proof steps explicitly | `cargo run --release --bin click -- audit --claim mdtests/a_refuted_match_arm_bridge_at_function_exit_uses_propagated_false.md:25:5 mdtests/a_refuted_match_arm_bridge_at_function_exit_uses_propagated_false.md` |
| audit `mdtests/branch_arm_finish.md:33:13` | retained replay: `branch_arm_finish.md:24:3 (in pick)` tactic 3: `step()` ran past the end of its branch body; an arm of `branch` must stop at the shared continuation | `cargo run --release --bin click -- audit --claim mdtests/branch_arm_finish.md:33:13 mdtests/branch_arm_finish.md` |
| audit `mdtests/match_after_deferred_outcome_guard.md:19:5` | cold replay: `match_after_deferred_outcome_guard.md:18:3 (in read)`: checked-only verification forbids implicit tail; write its proof steps explicitly | `cargo run --release --bin click -- audit --claim mdtests/match_after_deferred_outcome_guard.md:19:5 mdtests/match_after_deferred_outcome_guard.md` |
| audit `mdtests/partial_join_return_bare_close.md:62:31` | cold replay: `partial_join_return_bare_close.md:57:3 (in by_match)`: checked-only verification forbids implicit tail; write its proof steps explicitly | `cargo run --release --bin click -- audit --claim mdtests/partial_join_return_bare_close.md:62:31 mdtests/partial_join_return_bare_close.md` |
| test `click-kernel kernel::proof::term_rewrite::retained_integer::scaling_tests::exact_observation_rewrite_uses_retained_integer_dags` | assertion `left == right` failed: size=16, unrelated=128 | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=kernel::proof::term_rewrite::retained_integer::scaling_tests::exact_observation_rewrite_uses_retained_integer_dags)'` |
| test `click-verifier surface::expansion::tests::a_written_scripts_implicit_tail_is_an_expansion_site` | panicked at verifier/../src/surface/expansion/tests.rs:4873:5; the message is the Click source it checked | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::expansion::tests::a_written_scripts_implicit_tail_is_an_expansion_site)'` |
| test `click-verifier surface::proof::proof_object::execution_joins::scaling_tests::terminal_route::terminal_route_joins_share_publication_along_an_early_return_chain` | terminal-route thread: Any { .. } | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::proof::proof_object::execution_joins::scaling_tests::terminal_route::terminal_route_joins_share_publication_along_an_early_return_chain)'` |
| test `click-verifier surface::proof::proof_object::tests::branch_theorem_search_retains_checked_arm_steps_and_scales` | assertion failed: matches!(terminal.certificate().steps(), | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::proof::proof_object::tests::branch_theorem_search_retains_checked_arm_steps_and_scales)'` |
| test `click-verifier surface::proof::proof_object::tests::decided_execution_branch_retains_one_checked_path_without_copying_context` | assertion failed: matches!(decided.certificate().steps(), | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::proof::proof_object::tests::decided_execution_branch_retains_one_checked_path_without_copying_context)'` |
| test `click-verifier surface::proof::proof_object::tests::terminal_execution_branch_retains_distinct_outcomes_as_a_logical_if` | assertion failed: matches!(joined.certificate().steps(), | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::proof::proof_object::tests::terminal_execution_branch_retains_distinct_outcomes_as_a_logical_if)'` |
| test `click-verifier surface::tests::diagnostic_tests::a_refused_planned_step_is_an_internal_error_naming_the_step` | the planned step is refused: [VerifiedPureTheorem { theorem_definition: TheoremDefinition { kind: Proved, generic_pointer_parameters: {}, body: DeclarationBody { name: Some(SourcePosition { line: 7, column: 9, origin: None }), grouped_proof: None, open: Some(SourcePosition { line: 7, column: 55, or… | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::tests::diagnostic_tests::a_refused_planned_step_is_an_internal_error_naming_the_step)'` |
| test `click-verifier surface::tests::expansion_tests::cpp_templated_method_call_branch_expands_and_replays` | panicked at verifier/../src/surface/tests/expansion_tests.rs:8451:5; the message is the Click source it checked | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::tests::expansion_tests::cpp_templated_method_call_branch_expands_and_replays)'` |
| test `click-verifier surface::tests::expansion_tests::post_execution_solve_unfolds_predicate_goal_explicitly` | assertion `left != right` failed: the expansion should expose its checked outcome condition | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::tests::expansion_tests::post_execution_solve_unfolds_predicate_goal_explicitly)'` |
| test `click-verifier surface::tests::expansion_tests::selected_tactic_batch_preserves_checked_loop_and_branch_routing` | mdtests/loop_after_proof_branch_expands.md: selected function `count_after_guard` grouped contract proof tactic 3 retained no expansion | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::tests::expansion_tests::selected_tactic_batch_preserves_checked_loop_and_branch_routing)'` |
| test `click-verifier surface::tests::expansion_tests::short_circuit_return_expands_after_an_early_return` | called `Result::unwrap()` on an `Err` value: proof expansion is unavailable for `has_header`: surface/certificate path coverage diverged at p1: surface has 1 paths but frame certificate has 3 | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::tests::expansion_tests::short_circuit_return_expands_after_an_early_return)'` |
| test `click-verifier surface::tests::loop_tests::pointer_cursor_invariant_expands_and_replays` | assertion `left == right` failed: verifying "cursor-loop.c"; | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::tests::loop_tests::pointer_cursor_invariant_expands_and_replays)'` |
| test `click-verifier surface::tests::scaling_tests::completed_early_return_contexts_are_reused_for_certification` | context-reuse thread: Any { .. } | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::tests::scaling_tests::completed_early_return_contexts_are_reused_for_certification)'` |
| test `click-verifier surface::tests::scaling_tests::early_return_finishing_shares_path_prefixes` | materialized outcome facts grew faster than the paths it finishes: [36, 104, 336]; all curves: [("proof completion", [90, 166, 318]), ("proof context finishing", [4082, 7382, 13982]), ("contract path preparation", [0, 0, 0]), ("contract claim: proposition", [7, 11, 19]), ("path theorem premises", [… | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::tests::scaling_tests::early_return_finishing_shares_path_prefixes)'` |
| test `click-verifier surface::tests::scaling_tests::early_return_finishing_shares_path_prefixes_through_64_returns` | materialized outcome facts grew faster than the paths it finishes: [104, 336, 1184, 4416]; all curves: [("proof completion", [166, 318, 622, 1230]), ("proof context finishing", [7382, 13982, 27182, 53582]), ("contract path preparation", [0, 0, 0, 0]), ("contract claim: proposition", [11, 19, 35, 67… | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::tests::scaling_tests::early_return_finishing_shares_path_prefixes_through_64_returns)'` |
| test `click-verifier surface::tests::step_shape_scaling_tests::heap_object_stores_and_releases_cost_the_same_at_every_position` | heap_objects at 12: a step's work drifts with the statements before it: [("assign p# = make_box();", [167, 175, 182, 186, 192, 196, 207, 211, 214, 218, 230, 234]), ("drop_box(p#);", [539, 474, 464, 456, 454, 446, 440, 432, 428, 420, 414, 404]), ("unfold tactic", [142, 173, 181, 187, 193, 197, 203, … | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::tests::step_shape_scaling_tests::heap_object_stores_and_releases_cost_the_same_at_every_position)'` |
| test `click-verifier surface::tests::step_shape_scaling_tests::later_loop_clauses_ignore_unreferenced_parameters` | second loop work with 4/16/48 unrelated parameters: [3341, 3437, 3693] | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::tests::step_shape_scaling_tests::later_loop_clauses_ignore_unreferenced_parameters)'` |
| test `click-verifier surface::tests::step_shape_scaling_tests::releasing_one_box_ignores_private_pointer_slots` | one release scans unrelated private slots: [[489, 404], [515, 404], [565, 404], [663, 404]] | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::tests::step_shape_scaling_tests::releasing_one_box_ignores_private_pointer_slots)'` |
| test `click-verifier surface::tests::step_shape_scaling_tests::repeated_writing_calls_ignore_unrelated_folded_owners` | catching up the call cell index revisits folded owners: [[5203, 3910, 4474, 4347], [7227, 3930, 4490, 4363], [11275, 3970, 4522, 4395], [19371, 4050, 4586, 4459]] | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --lib -E 'test(=surface::tests::step_shape_scaling_tests::repeated_writing_calls_ignore_unrelated_folded_owners)'` |
| test `clicklang::bin/click audit::tests::audits_an_undecided_wide_guard_after_a_recursive_call` | the undecided C guard should expand to an anchored proof `if`: import click::separation; | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --bin click -E 'test(=audit::tests::audits_an_undecided_wide_guard_after_a_recursive_call)'` |
| test `clicklang::bin/click audit::tests::reduced_arena_init_fixtures_audit_every_site` | mdtests/loop_after_proof_branch_expands.md:45:13 should audit: expansion: selected function `count_after_guard` grouped contract proof tactic 3 retained no expansion | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --bin click -E 'test(=audit::tests::reduced_arena_init_fixtures_audit_every_site)'` |
| test `clicklang::bin/click tests::verification_preserves_diagnoses_through_loop_and_contract_wrappers` | loop_invariant_viewable_range_false_at_entry_is_refused_at_entry.md: internal error: proof search planned a step that Click's own check refused; this is a Click defect, not an error in the proof | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --bin click -E 'test(=tests::verification_preserves_diagnoses_through_loop_and_contract_wrappers)'` |
| test `clicklang::cpp_import cpp_expansion_names_the_capture_by_its_call_result` | panicked at tests/cpp_import.rs:17886:5; the message is the Click source it checked | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test cpp_import -E 'test(=cpp_expansion_names_the_capture_by_its_call_result)'` |
| test `clicklang::cpp_import cpp_expansion_writes_a_branch_over_a_struct_reference_by_its_field_offline` | panicked at tests/cpp_import.rs:17973:5; the message is the Click source it checked | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test cpp_import -E 'test(=cpp_expansion_writes_a_branch_over_a_struct_reference_by_its_field_offline)'` |
| test `clicklang::cpp_import scalar_int32_profile_joins_a_caught_throw_inside_conditional_cleanup` | expand the mixed outcome proof: `demo.click:28:11 (in caller)` proof step tactic 2: kernel rejected the checked `ensuring` interface: a branch arm does not reach the shared continuation | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test cpp_import -E 'test(=scalar_int32_profile_joins_a_caught_throw_inside_conditional_cleanup)'` |
| test `clicklang::documentation local_markdown_links_resolve` | broken local links: /home/runner/work/click/click/docs/internals/proof-objects.md: local link ../../src/surface/proof/driver/branching.rs escapes docs/ and won't be published | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test documentation -E 'test(=local_markdown_links_resolve)'` |

## Failures sharing a diagnostic

- 4 × cold replay: `…`: checked-only verification forbids implicit tail; write its proof steps explicitly: `mdtests/a_refuted_match_arm_bridge_at_function_exit_is_checked.md:27:5`, `mdtests/a_refuted_match_arm_bridge_at_function_exit_uses_propagated_false.md:25:5`, `mdtests/match_after_deferred_outcome_guard.md:19:5`, `mdtests/partial_join_return_bare_close.md:62:31`
- 2 × panicked at tests/cpp_import.rs:N:N; the message is the Click source it checked: `clicklang::cpp_import cpp_expansion_names_the_capture_by_its_call_result`, `clicklang::cpp_import cpp_expansion_writes_a_branch_over_a_struct_reference_by_its_field_offline`

## Fixed since the previous night

- `audit:examples/rbtree/rbtree-erase/rbtree_erase_augmented.click`
- `audit:examples/rbtree/rbtree-model/rbtree_erase_child.click:735:88`
- `audit:examples/rbtree/rbtree-model/rbtree_model.click:6994:13`
- `audit:examples/rbtree/rbtree-model/rbtree_model.click:7086:13`
- `audit:mdtests/equal_object_origins_frame_neighbor_fields.md`
- `audit:mdtests/rb_replace_node_with_children.md`
- `audit:mdtests/rotation_model_preserved.md`
- `audit:mdtests/solve_drops_a_conjunct_of_a_guarded_memset_postcondition.md:28:1`
- `audit:mdtests/strcmp_content.md:42:9`
- `audit:mdtests/unfold_region_then_write_a_descriptor_of_its_type.md`
- `example:rbtree/rbtree-erase`
- `integration:json-c-array-delete-tail`
- `lowering:fact-stability differs`
- `mdtest:equal_object_origins_frame_neighbor_fields.md`
- `mdtest:rb_replace_node_keeps_parent_link.md`
- `mdtest:rb_replace_node_with_children.md`
- `mdtest:rotation_model_preserved.md`
- `mdtest:unfold_region_then_write_a_descriptor_of_its_type.md`
- `test:click-kernel kernel::equality_graph::machine_relations_tests::scaling_tests::widened_native_narrow_operators_are_linear`
- `test:click-verifier program_tests::linux_rbtree::linux_rbtree_locked_contracts_verify_offline`
- `test:click-verifier surface::proof::raise_lower_audit::tests::native_equalities_over_retained_folds_raise_as_integer_observations`
- `test:click-verifier surface::tests::expansion_tests::borrowed_resource_receipts_survive_post_return_folds`
- `test:click-verifier surface::tests::expansion_tests::quantified_old_equality_keeps_its_introduced_binder`
- `test:click-verifier surface::tests::expansion_tests::replacement_with_children_preserves_pointer_values_across_stores`
- `test:click-verifier surface::tests::scaling_tests::framed_field_cells_back_edge_closure_follows_its_certificate`
- `test:clicklang::examples own_project_guide_sessions_match_the_label_example`
- `test:clicklang::examples rbtree_erase_black_leaf_requires_the_fixup_parent`
- `test:clicklang::examples rbtree_erase_black_successor_requires_its_old_parent_as_fixup_parent`
- `test:clicklang::examples rbtree_erase_black_successor_requires_the_fixup_parent`
- `test:clicklang::examples rbtree_erase_child_successor_requires_blackening`
- `test:clicklang::examples rbtree_erase_child_successor_requires_no_fixup`
- `test:clicklang::examples rbtree_erase_child_successor_requires_parent_color_write`
- `test:clicklang::examples rbtree_erase_deep_black_leaf_requires_the_splice_parent`
- `test:clicklang::examples rbtree_erase_deep_successor_refuses_the_wrong_replacement_parent`
- `test:clicklang::examples rbtree_erase_general_explicit_closers_preserve_ownership`
- `test:clicklang::examples rbtree_erase_left_child_requires_blackening`
- `test:clicklang::examples rbtree_erase_left_child_requires_no_fixup`
- `test:clicklang::examples rbtree_erase_red_leaf_requires_no_fixup`
- `test:clicklang::examples rbtree_erase_red_successor_requires_no_fixup`
- `test:clicklang::examples rbtree_erase_refuses_a_skipped_left_child_parent_color`
- `test:clicklang::examples rbtree_erase_refuses_a_skipped_right_child_parent_color`
- `test:clicklang::examples rbtree_erase_refuses_a_skipped_root_replacement`
- `test:clicklang::examples rbtree_erase_right_child_requires_blackening`
- `test:clicklang::examples rbtree_erase_right_child_requires_no_fixup`
- `test:clicklang::examples rbtree_erase_successor_refuses_a_skipped_parent_color_write`
- `test:clicklang::examples rbtree_erase_successor_requires_root_replacement`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_proves_original_body`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_rejects_false_final_checksum`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_rejects_false_induction_and_final_bounds`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_rejects_false_recombined_prefix_a`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_rejects_false_recombined_prefix_b`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_rejects_false_tail_state_and_ranking`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_rejects_false_vector_prefix_a`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_rejects_stale_scalar_a`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_rejects_wrong_scalar_byte`
- `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_tools_recheck_original_contract`

## Failing last night, not run tonight

- `clippy:clippy`

## Lowering audits

Fact-stability `differs` and `paths` fail the night; the raise/lower counts are tracked, and a rise in any outcome but `same` is flagged.

| Audit | Outcome | Tonight | Previous | Change |
|---|---|---|---|---|
| fact-stability | `failing` | 0 | 27 | -27 |
| fact-stability | `checked` | 935327 | 1060183 | -124856 |
| fact-stability | `tracked` | 512 | 512 | +0 |
| fact-stability | `unexpected` | 0 | 5 | -5 |
| fact-stability | `read-resolved` | 1 | 1 | +0 |
| fact-stability | `refused` | 512 | 512 | +0 |
| raise-lower | `failing` | 72 | 112 | -40 |
| raise-lower | `checked` | 168917 | 168052 | +865 |
| raise-lower | `tracked` | 0 | 0 | +0 |
| raise-lower | `unexpected` | 0 | 5 | -5 |
| raise-lower | `differs` | 59 | 98 | -39 |
| raise-lower | `same` | 168851 | 167948 | +903 |
| raise-lower | `unlowered` | 1 | 3 | -2 |
| raise-lower | `unraised` | 12 | 11 | **+1** (rose) |

## Audits

- fact-stability: **0 failing** of 935327 checked (-27 since the previous night); 512 tracked; 0 containers did not verify as expected
- raise-lower: **72 failing** of 168917 checked (-40 since the previous night); 0 tracked; 0 containers did not verify as expected

Every failure, with its first night and the command that reproduces it, is in `failures.tsv` beside this report (`git show FETCH_HEAD:failures.tsv`).

### New tonight

| Id | Audit | Outcome | Kind | Container | Claim or site | Fact | Reproduce |
|---|---|---|---|---|---|---|---|
| `1ae3bb5e8cd0` | expansion | `failed` | `site` | `mdtests/partial_join_return_bare_close.md` | `mdtests/partial_join_return_bare_close.md:62:31` | `cold replay: `partial_join_return_bare_close.md:57:3 (in by_match)`: checked-only verification forbids implicit tail; write its proof steps explicitly` | `cargo run --release --bin click -- audit --claim mdtests/partial_join_return_bare_close.md:62:31 mdtests/partial_join_return_bare_close.md` |
| `1c6bc0b7e67a` | expansion | `failed` | `site` | `mdtests/branch_arm_finish.md` | `mdtests/branch_arm_finish.md:33:13` | `retained replay: `branch_arm_finish.md:24:3 (in pick)` tactic 3: `step()` ran past the end of its branch body; an arm of `branch` must stop at the shared continuation` | `cargo run --release --bin click -- audit --claim mdtests/branch_arm_finish.md:33:13 mdtests/branch_arm_finish.md` |
| `40e7010b76eb` | raise-lower | `unraised` | `and/and/condition:Compare(int32 <=)` | `mdtests/loop_invariant_viewable_range_false_at_entry_is_refused_at_entry.md` | `loop_invariant_viewable_range_false_at_entry_is_refused_at_entry.md:35:3` | `0 <= 0 and 0 <= n and false == true` | `click audit raise-lower --claim loop_invariant_viewable_range_false_at_entry_is_refused_at_entry.md:35:3 mdtests/loop_invariant_viewable_range_false_at_entry_is_refused_at_entry.md` |
| `6235df96288d` | expansion | `failed` | `site` | `mdtests/match_after_deferred_outcome_guard.md` | `mdtests/match_after_deferred_outcome_guard.md:19:5` | `cold replay: `match_after_deferred_outcome_guard.md:18:3 (in read)`: checked-only verification forbids implicit tail; write its proof steps explicitly` | `cargo run --release --bin click -- audit --claim mdtests/match_after_deferred_outcome_guard.md:19:5 mdtests/match_after_deferred_outcome_guard.md` |
| `dba49e6e0f54` | expansion | `failed` | `site` | `mdtests/a_refuted_match_arm_bridge_at_function_exit_uses_propagated_false.md` | `mdtests/a_refuted_match_arm_bridge_at_function_exit_uses_propagated_false.md:25:5` | `cold replay: `a_refuted_match_arm_bridge_at_function_exit_uses_propagated_false.md:24:3 (in id)`: checked-only verification forbids implicit tail; write its proof steps explicitly` | `cargo run --release --bin click -- audit --claim mdtests/a_refuted_match_arm_bridge_at_function_exit_uses_propagated_false.md:25:5 mdtests/a_refuted_match_arm_bridge_at_function_exit_uses_propagated_false.md` |
| `e6e795d86ccf` | expansion | `failed` | `site` | `mdtests/a_refuted_match_arm_bridge_at_function_exit_is_checked.md` | `mdtests/a_refuted_match_arm_bridge_at_function_exit_is_checked.md:27:5` | `cold replay: `a_refuted_match_arm_bridge_at_function_exit_is_checked.md:26:3 (in id)`: checked-only verification forbids implicit tail; write its proof steps explicitly` | `cargo run --release --bin click -- audit --claim mdtests/a_refuted_match_arm_bridge_at_function_exit_is_checked.md:27:5 mdtests/a_refuted_match_arm_bridge_at_function_exit_is_checked.md` |

### By shape

| Audit | Outcome | Kind | Failures | New | Example | Reproduce the example |
|---|---|---|---|---|---|---|
| raise-lower | `differs` | `ResourceSeparate` | 40 | 0 | `mdtests/a_store_to_a_retained_child_read_is_not_framed.md`: `separate(memory(p[0..8]), memory(n->right))` | `click audit raise-lower --claim a_store_to_a_retained_child_read_is_not_framed.md:76:3 mdtests/a_store_to_a_retained_child_read_is_not_framed.md` |
| raise-lower | `differs` | `ResourceContains` | 12 | 0 | `mdtests/a_store_to_a_retained_child_read_is_not_framed.md`: `contains(memory(n->right), memory(n->left))` | `click audit raise-lower --claim a_store_to_a_retained_child_read_is_not_framed.md:76:3 mdtests/a_store_to_a_retained_child_read_is_not_framed.md` |
| expansion | `failed` | `site` | 5 | 5 | `mdtests/a_refuted_match_arm_bridge_at_function_exit_is_checked.md`: `cold replay: `a_refuted_match_arm_bridge_at_function_exit_is_checked.md:26:3 (in id)`: checked-only verification forbids implicit tail; write its proof steps explicitly` | `cargo run --release --bin click -- audit --claim mdtests/a_refuted_match_arm_bridge_at_function_exit_is_checked.md:27:5 mdtests/a_refuted_match_arm_bridge_at_function_exit_is_checked.md` |
| raise-lower | `unraised` | `condition:IntegerEqual` | 5 | 0 | `examples/rust-parse-u32/parse.click`: `to_integer(sum) == to_integer(value) * 10 + (to_integer(at(statement(4).statement(1).call(__rust_q_I2_u8_I14_is_ascii_digit, 0).entry, bytes[i])) - 48)` | `click audit raise-lower --claim parse.click:106:3 examples/rust-parse-u32/parse.click` |
| raise-lower | `differs` | `condition:IntegerEqual` | 4 | 0 | `mdtests/fold_reading_a_viewed_array_is_nonnegative_over_its_own_range.md`: `unmarked(old(v), lo, hi) == unmarked(old(v), lo, 1073741822) + to_integer(if old(v[1073741822]) == 0 { 1 } else { 0 })` | `click audit raise-lower --claim fold_reading_a_viewed_array_is_nonnegative_over_its_own_range.md:36:5 mdtests/fold_reading_a_viewed_array_is_nonnegative_over_its_own_range.md` |
| raise-lower | `unraised` | `condition:Compare(uint8 ==)` | 2 | 0 | `examples/rust-parse-u32/parse.click`: `b == at(statement(4).statement(0).exit, bytes[i])` | `click audit raise-lower --claim parse.click:106:3 examples/rust-parse-u32/parse.click` |
| raise-lower | `differs` | `condition:Compare(int16 ==)` | 1 | 0 | `mdtests/narrow_specification_arithmetic_is_the_operator_at_its_type.md`: `(~(a as int32) & b as int32) as int16 == (~a & b)` | `click audit raise-lower --claim narrow_specification_arithmetic_is_the_operator_at_its_type.md:38:5 mdtests/narrow_specification_arithmetic_is_the_operator_at_its_type.md` |
| raise-lower | `differs` | `condition:Compare(uint16 ==)` | 1 | 0 | `mdtests/narrow_specification_arithmetic_is_the_operator_at_its_type.md`: `(a as int32 ^ b as int32) as uint16 == (a ^ b)` | `click audit raise-lower --claim narrow_specification_arithmetic_is_the_operator_at_its_type.md:33:5 mdtests/narrow_specification_arithmetic_is_the_operator_at_its_type.md` |
| raise-lower | `differs` | `equal:algebraic` | 1 | 0 | `examples/rust-parse-u32/parse.click`: `<unnamed A> == click::rust::u32::checked_add(product, (b - 48 as u32))` | `click audit raise-lower --claim parse.click:106:3 examples/rust-parse-u32/parse.click` |
| raise-lower | `unlowered` | `condition:Compare(int32 ==)` | 1 | 0 | `mdtests/a_typed_load_argument_infers_a_generic_type_parameter.md`: `pick::<int32>(old(p[0]), old(p[0])) == pick::<int32>(old(p[0]), old(p[0]))` | `click audit raise-lower --claim a_typed_load_argument_infers_a_generic_type_parameter.md:23:5 mdtests/a_typed_load_argument_infers_a_generic_type_parameter.md` |
| raise-lower | `unraised` | `and/and/condition:Compare(int32 <=)` | 1 | 1 | `mdtests/loop_invariant_viewable_range_false_at_entry_is_refused_at_entry.md`: `0 <= 0 and 0 <= n and false == true` | `click audit raise-lower --claim loop_invariant_viewable_range_false_at_entry_is_refused_at_entry.md:35:3 mdtests/loop_invariant_viewable_range_false_at_entry_is_refused_at_entry.md` |
| raise-lower | `unraised` | `and/condition:Compare(uint8 <=)` | 1 | 0 | `examples/rust-parse-u32/parse.click`: `48 <= at(statement(4).statement(0).exit, bytes[i]) and at(statement(4).statement(0).exit, bytes[i]) <= 57` | `click audit raise-lower --claim parse.click:106:3 examples/rust-parse-u32/parse.click` |
| raise-lower | `unraised` | `and/implies/and/condition:Compare(uint8 <=)` | 1 | 0 | `examples/rust-parse-u32/parse.click`: `(click::bytes::ascii_digit(at(statement(4).statement(0).exit, bytes[i])) implies 48 <= at(statement(4).statement(0).exit, bytes[i]) and at(statement(4).statement(0).exit, bytes[i]) <= 57) and (48 <= at(statement(4).statement(0).exit, bytes[i]) and at(statement(4).statement(0).exit, bytes[i]) <= 57 i` | `click audit raise-lower --claim parse.click:106:3 examples/rust-parse-u32/parse.click` |
| raise-lower | `unraised` | `condition:Compare(uint8 <=)` | 1 | 0 | `examples/rust-parse-u32/parse.click`: `48 <= at(statement(4).statement(0).exit, bytes[i])` | `click audit raise-lower --claim parse.click:106:3 examples/rust-parse-u32/parse.click` |
| raise-lower | `unraised` | `predicate` | 1 | 0 | `examples/rust-parse-u32/parse.click`: `click::bytes::ascii_digit(at(statement(4).statement(0).exit, bytes[i]))` | `click audit raise-lower --claim parse.click:106:3 examples/rust-parse-u32/parse.click` |

## Slowest checks

| Check | Time |
|---|---|
| `test:click-verifier surface::tests::execution_tests::every_mdtest_names_each_read_once` | 644.4s |
| `test:clicklang::compiler_import pinned_zlib_incremental_c_matches_checked_shared_specification_offline` | 380.1s |
| `test:clicklang::compiler_import pinned_zlib_canonical_seed_matches_checked_shared_specification_offline` | 335.3s |
| `test:clicklang::rust_import adler2_helpers::charon_adler2_general_compute_tools_recheck_original_contract` | 305.4s |
| `test:clicklang::compiler_import pinned_zlib_full_stream_matches_checked_shared_specification_offline` | 295.7s |
| `test:clicklang::compiler_import pinned_zlib_stream_matches_checked_shared_specification_offline` | 285.1s |
| `test:clicklang::compiler_import pinned_zlib_seeded_batch_lemmas_have_checked_bodies` | 208.4s |
| `test:clicklang::rust_import adler2_helpers::adler32_prepared_demonstration_verifies_offline` | 202.4s |
| `test:clicklang::compiler_import pinned_zlib_full_stream_lemmas_have_checked_bodies` | 201.7s |
| `test:clicklang::compiler_import pinned_zlib_canonical_seed_lemmas_have_checked_bodies` | 193.0s |
| `test:clicklang::compiler_import pinned_zlib_nmax_batch_matches_checked_shared_specification_offline` | 167.6s |
| `example:rbtree/rbtree-augmented` | 157.2s |
| `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_tools_recheck_original_contract` | 154.9s |
| `test:clicklang::compiler_import pinned_zlib_repeated_blocks_match_checked_shared_specification_offline` | 144.8s |
| `test:click-verifier program_tests::linux_rbtree::linux_rbtree_locked_contracts_verify_offline` | 124.5s |

