# Nightly 2026-12-29 at 5976a08b9836

Run: https://github.com/clicklang/click/actions/runs/52546540511
**6 failing**: 6 new, 0 persisting; 5 fixed since 11bbb1953ea1

**Lowering audits rose:** raise-lower `unlowered` 7 → 8

| Job or phase | Result | Time |
|---|---|---|
| job `slow-tests` | failure | |
| job `expansion-audit` | success | |
| job `raise-lower-audit` | success | |
| job `fact-stability-audit` | success | |
| job `integrations` | failure | |
| `expansion` | passed | 37m11s |
| `fact-stability` | passed | 2m26s |
| `raise-lower` | passed | 2m32s |
| `clippy` | passed | 3m13s |
| `tests-1/3` | exit 100 | 36m26s |
| `fixtures` | exit 100 | 4m37s |
| `tests-2/3` | exit 100 | 46m47s |
| `tests-3/3` | exit 100 | 42m36s |

## New failures

| Check | First line | Reproduce |
|---|---|---|
| integration `cjson` | failed: cjson-parse-string-tokens.click | `scripts/integrations.sh cjson` |
| mdtest `array_fact_does_not_survive_a_callee_that_frees_the_array.md` | expected failure containing `a fact about `a` as a whole does not carry across the release of `a`. Only a step the kernel proves leaves the whole object alone carries one, and a stated `separate(...)` is not read here.`, got ``26:3 (in caller)` tactic 10: `have` failed for `icount(a, 0, 1) == 5`: `… | `RUST_MIN_STACK=8388608 MDTEST_FILTER=array_fact_does_not_survive_a_callee_that_frees_the_array.md cargo test --test mdtests -- --exact mdtests` |
| mdtest `symbolic_owned_pieces_caller_must_prove_separation.md` | expected failure containing `missing resource fact`, got ``22:1 (in call_pieces)` tactic 0: `step()` could not verify C operation: call cannot finish with unresolved proof obligations: context: memory borrowed by two arguments must be separate | `RUST_MIN_STACK=8388608 MDTEST_FILTER=symbolic_owned_pieces_caller_must_prove_separation.md cargo test --test mdtests -- --exact mdtests` |
| test `clicklang::rust_import adler2_helpers::charon_adler2_resumed_client_tools_check_all_original_bodies` | ["expand", "--claim", "/tmp/click-rust-fixture-part-27364-0/design/adler32/project/adler2/borrow.click:4219:3", "--in-place"]: stdout: stderr: click: expanding `adler_resumed::resumed` grouped contract proof at line 4219, column 3: the expansion did not parse as Click (report this as a bug) | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test rust_import -E 'test(=adler2_helpers::charon_adler2_resumed_client_tools_check_all_original_bodies)'` |
| test `clicklang::rust_import charon_stack_transport_repairs_expand_and_replay` | recursive-drop: expanding `__rust_q_I14_recursive_drop_T36___rust_q_I14_recursive_drop_I5_Stack_I3_pop` grouped contract proof at line 104, column 7: the expansion did not parse as Click (report this as a bug) | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test rust_import -E 'test(=charon_stack_transport_repairs_expand_and_replay)'` |
| test `clicklang::rust_import charon_vector_loan_proofs_expand_and_replay` | write_right: expanding `__rust_q_I16_borrowed_vectors_I11_write_right` grouped contract proof at line 538, column 3: the expansion did not parse as Click (report this as a bug) | `RUST_MIN_STACK=8388608 CLICK_NIGHTLY=1 cargo nextest run --run-ignored all --test rust_import -E 'test(=charon_vector_loan_proofs_expand_and_replay)'` |

## Fixed since the previous night

- `audit:examples/rbtree/rbtree-augmented/rbtree_size_insert_mirrored_double_rotation.click`
- `example:rbtree/rbtree-augmented`
- `test:click-verifier surface::proof::proof_object::tests::contextual_store_step_scales_with_unrelated_named_facts`
- `test:clicklang::bin/click tests::documented_entry_restrictions_report_contract_errors`
- `test:clicklang::examples rbtree_sized_mirrored_double_rotation_retained_session_expansion_rechecks`

## Lowering audits

Fact-stability `differs` and `paths` fail the night; the raise/lower counts are tracked, and a rise in any outcome but `same` is flagged.

| Audit | Outcome | Tonight | Previous | Change |
|---|---|---|---|---|
| fact-stability | `failing` | 0 | 0 | +0 |
| fact-stability | `checked` | 1023944 | 1013067 | +10877 |
| fact-stability | `tracked` | 242 | 242 | +0 |
| fact-stability | `unexpected` | 0 | 1 | -1 |
| fact-stability | `read-resolved` | 1 | 1 | +0 |
| fact-stability | `refused` | 242 | 242 | +0 |
| raise-lower | `failing` | 33 | 115 | -82 |
| raise-lower | `checked` | 197662 | 195180 | +2482 |
| raise-lower | `tracked` | 0 | 0 | +0 |
| raise-lower | `unexpected` | 0 | 1 | -1 |
| raise-lower | `differs` | 9 | 84 | -75 |
| raise-lower | `same` | 197632 | 195085 | +2547 |
| raise-lower | `unlowered` | 8 | 7 | **+1** (rose) |
| raise-lower | `unraised` | 16 | 24 | -8 |

## Audits

- fact-stability: **0 failing** of 1023944 checked (+0 since the previous night); 242 tracked; 0 containers did not verify as expected
- raise-lower: **33 failing** of 197662 checked (-82 since the previous night); 0 tracked; 0 containers did not verify as expected

Every failure, with its first night and the command that reproduces it, is in `failures.tsv` beside this report (`git show FETCH_HEAD:failures.tsv`).

### New tonight

| Id | Audit | Outcome | Kind | Container | Claim or site | Fact | Reproduce |
|---|---|---|---|---|---|---|---|
| `0d31e8f3d4f5` | raise-lower | `unlowered` | `predicate:internal` | `mdtests/pointers_in_one_allocation_can_be_too_far_apart_to_subtract.md` | `pointers_in_one_allocation_can_be_too_far_apart_to_subtract.md:12:5` | `defined((char *)p + 5000000000000000000 - (char *)p + -5000000000000000000)` | `click audit raise-lower --claim pointers_in_one_allocation_can_be_too_far_apart_to_subtract.md:12:5 mdtests/pointers_in_one_allocation_can_be_too_far_apart_to_subtract.md` |
| `268ac1b9921c` | raise-lower | `unlowered` | `predicate` | `mdtests/a_proof_may_address_a_local_another_function_shares_the_name_of.md` | `a_proof_may_address_a_local_another_function_shares_the_name_of.md:41:3` | `ok2(&i)` | `click audit raise-lower --claim a_proof_may_address_a_local_another_function_shares_the_name_of.md:41:3 mdtests/a_proof_may_address_a_local_another_function_shares_the_name_of.md` |
| `2fc0f218ab69` | raise-lower | `unraised` | `not/equal:algebraic` | `mdtests/a_node_stays_usable_while_a_returned_list_may_hold_it.md` | `a_node_stays_usable_while_a_returned_list_may_hold_it.md:61:119` | `not (<unnamed A> == Links::Nil)` | `click audit raise-lower --claim a_node_stays_usable_while_a_returned_list_may_hold_it.md:61:119 mdtests/a_node_stays_usable_while_a_returned_list_may_hold_it.md` |
| `612dac252c3c` | raise-lower | `unlowered` | `predicate:internal` | `mdtests/a_pointer_distance_at_byte_offsets_must_fit.md` | `a_pointer_distance_at_byte_offsets_must_fit.md:12:5` | `defined((char *)p + 8000000000000000000 - (char *)p + -8000000000000000000)` | `click audit raise-lower --claim a_pointer_distance_at_byte_offsets_must_fit.md:12:5 mdtests/a_pointer_distance_at_byte_offsets_must_fit.md` |
| `d8a8e23fc63c` | raise-lower | `unlowered` | `and/implies/condition:Compare(int32 ==)` | `mdtests/a_proof_may_address_a_local_another_function_shares_the_name_of.md` | `a_proof_may_address_a_local_another_function_shares_the_name_of.md:41:3` | `(ok2(&i) implies idp(&i) == 1) and (idp(&i) == 1 implies ok2(&i))` | `click audit raise-lower --claim a_proof_may_address_a_local_another_function_shares_the_name_of.md:41:3 mdtests/a_proof_may_address_a_local_another_function_shares_the_name_of.md` |
| `db9f85d33b0d` | raise-lower | `unraised` | `ResourceContains` | `mdtests/a_node_stays_usable_while_a_returned_list_may_hold_it.md` | `a_node_stays_usable_while_a_returned_list_may_hold_it.md:61:119` | `contains(list_at(r), region(6).footprint)` | `click audit raise-lower --claim a_node_stays_usable_while_a_returned_list_may_hold_it.md:61:119 mdtests/a_node_stays_usable_while_a_returned_list_may_hold_it.md` |
| `dc1c5946650a` | raise-lower | `unraised` | `not/equal:algebraic` | `mdtests/a_node_is_not_usable_after_a_call_returns_a_list_that_owns_no_block.md` | `a_node_is_not_usable_after_a_call_returns_a_list_that_owns_no_block.md:72:119` | `not (<unnamed A> == Links::Nil)` | `click audit raise-lower --claim a_node_is_not_usable_after_a_call_returns_a_list_that_owns_no_block.md:72:119 mdtests/a_node_is_not_usable_after_a_call_returns_a_list_that_owns_no_block.md` |

### By shape

| Audit | Outcome | Kind | Failures | New | Example | Reproduce the example |
|---|---|---|---|---|---|---|
| raise-lower | `unraised` | `condition:Compare(int32 ==)` | 6 | 0 | `mdtests/a_first_statement_passes_the_address_of_a_parameter.md`: `k == 5` | `click audit raise-lower --claim a_first_statement_passes_the_address_of_a_parameter.md:59:5 mdtests/a_first_statement_passes_the_address_of_a_parameter.md` |
| raise-lower | `differs` | `predicate:internal` | 5 | 0 | `mdtests/two_cursors_of_one_buffer_can_be_too_far_apart.md`: `defined(&p[end] - &p[i])` | `click audit raise-lower --claim two_cursors_of_one_buffer_can_be_too_far_apart.md:12:5 mdtests/two_cursors_of_one_buffer_can_be_too_far_apart.md` |
| raise-lower | `unraised` | `implies/condition:Float64` | 4 | 0 | `mdtests/promises_a_library_contract_implies_are_accepted.md`: `x < float64_from_bits(0x0000000000000000u64) implies statement(1).call(fabs, 0).result == -x` | `click audit raise-lower --claim promises_a_library_contract_implies_are_accepted.md:33:1 mdtests/promises_a_library_contract_implies_are_accepted.md` |
| raise-lower | `differs` | `condition:Compare(int32 ==)` | 2 | 0 | `mdtests/decode_does_not_mix_up_two_members.md`: `click::bytes::decode<int32>(representation(statement(0).result, 0u64, 4u64)) == old(s->y)` | `click audit raise-lower --claim decode_does_not_mix_up_two_members.md:29:3 mdtests/decode_does_not_mix_up_two_members.md` |
| raise-lower | `unlowered` | `condition:PointerEqual` | 2 | 0 | `mdtests/cpp_returned_polymorphic_reference_must_be_live.md`: `call(same, 0).result == &square` | `click audit raise-lower --claim cpp_returned_polymorphic_reference_must_be_live.md:41:5 mdtests/cpp_returned_polymorphic_reference_must_be_live.md` |
| raise-lower | `unlowered` | `predicate:internal` | 2 | 2 | `mdtests/a_pointer_distance_at_byte_offsets_must_fit.md`: `defined((char *)p + 8000000000000000000 - (char *)p + -8000000000000000000)` | `click audit raise-lower --claim a_pointer_distance_at_byte_offsets_must_fit.md:12:5 mdtests/a_pointer_distance_at_byte_offsets_must_fit.md` |
| raise-lower | `unraised` | `implies/condition:Compare(int32 ==)` | 2 | 0 | `mdtests/a_first_statement_passes_the_address_of_a_parameter.md`: `8u64 == 8u64 implies k == 5` | `click audit raise-lower --claim a_first_statement_passes_the_address_of_a_parameter.md:59:5 mdtests/a_first_statement_passes_the_address_of_a_parameter.md` |
| raise-lower | `unraised` | `not/equal:algebraic` | 2 | 2 | `mdtests/a_node_is_not_usable_after_a_call_returns_a_list_that_owns_no_block.md`: `not (<unnamed A> == Links::Nil)` | `click audit raise-lower --claim a_node_is_not_usable_after_a_call_returns_a_list_that_owns_no_block.md:72:119 mdtests/a_node_is_not_usable_after_a_call_returns_a_list_that_owns_no_block.md` |
| raise-lower | `differs` | `condition:AddressEqual` | 1 | 0 | `mdtests/a_fold_may_hide_the_address_of_an_unaddressed_local.md`: `&i != 0` | `click audit raise-lower --claim a_fold_may_hide_the_address_of_an_unaddressed_local.md:28:3 mdtests/a_fold_may_hide_the_address_of_an_unaddressed_local.md` |
| raise-lower | `differs` | `condition:PointerEqual` | 1 | 0 | `mdtests/a_struct_copy_keeps_no_other_pointer_in_a_word.md`: `q == v` | `click audit raise-lower --claim a_struct_copy_keeps_no_other_pointer_in_a_word.md:21:3 mdtests/a_struct_copy_keeps_no_other_pointer_in_a_word.md` |
| raise-lower | `unlowered` | `ResourceSeparate` | 1 | 0 | `mdtests/cpp_a_call_writes_past_the_first_bytes_of_a_generic_value.md`: `separate(memory(v), memory(((char *)&v)[8]))` | `click audit raise-lower --claim cpp_a_call_writes_past_the_first_bytes_of_a_generic_value.md:41:3 mdtests/cpp_a_call_writes_past_the_first_bytes_of_a_generic_value.md` |
| raise-lower | `unlowered` | `and/implies/condition:Compare(int32 ==)` | 1 | 1 | `mdtests/a_proof_may_address_a_local_another_function_shares_the_name_of.md`: `(ok2(&i) implies idp(&i) == 1) and (idp(&i) == 1 implies ok2(&i))` | `click audit raise-lower --claim a_proof_may_address_a_local_another_function_shares_the_name_of.md:41:3 mdtests/a_proof_may_address_a_local_another_function_shares_the_name_of.md` |
| raise-lower | `unlowered` | `condition:Compare(uint8 ==)` | 1 | 0 | `mdtests/cpp_a_generic_store_replaces_a_known_byte_past_its_first_bytes.md`: `at(region(1).exit, v[1]) == 1` | `click audit raise-lower --claim cpp_a_generic_store_replaces_a_known_byte_past_its_first_bytes.md:35:3 mdtests/cpp_a_generic_store_replaces_a_known_byte_past_its_first_bytes.md` |
| raise-lower | `unlowered` | `predicate` | 1 | 1 | `mdtests/a_proof_may_address_a_local_another_function_shares_the_name_of.md`: `ok2(&i)` | `click audit raise-lower --claim a_proof_may_address_a_local_another_function_shares_the_name_of.md:41:3 mdtests/a_proof_may_address_a_local_another_function_shares_the_name_of.md` |
| raise-lower | `unraised` | `ResourceContains` | 1 | 1 | `mdtests/a_node_stays_usable_while_a_returned_list_may_hold_it.md`: `contains(list_at(r), region(6).footprint)` | `click audit raise-lower --claim a_node_stays_usable_while_a_returned_list_may_hold_it.md:61:119 mdtests/a_node_stays_usable_while_a_returned_list_may_hold_it.md` |
| raise-lower | `unraised` | `condition:Float64` | 1 | 0 | `mdtests/c_float_negation_of_any_float_operand_keeps_signed_zero.md`: `statement(0).call(identity, 0).result == x` | `click audit raise-lower --claim c_float_negation_of_any_float_operand_keeps_signed_zero.md:37:5 mdtests/c_float_negation_of_any_float_operand_keeps_signed_zero.md` |

## Slowest checks

| Check | Time |
|---|---|
| `test:click-verifier surface::tests::execution_tests::every_mdtest_names_each_read_once` | 829.8s |
| `test:clicklang::compiler_import pinned_zlib_full_stream_matches_checked_shared_specification_offline` | 365.1s |
| `test:clicklang::compiler_import pinned_zlib_incremental_c_matches_checked_shared_specification_offline` | 301.9s |
| `test:clicklang::rust_import charon_a_mutable_reference_cannot_exchange_the_loan_it_holds` | 298.9s |
| `test:clicklang::compiler_import pinned_zlib_canonical_seed_matches_checked_shared_specification_offline` | 268.9s |
| `test:clicklang::rust_import adler2_helpers::charon_adler2_general_compute_tools_recheck_original_contract` | 238.5s |
| `test:clicklang::rust_import adler2_helpers::adler32_prepared_demonstration_verifies_offline` | 238.0s |
| `test:clicklang::compiler_import pinned_zlib_canonical_seed_lemmas_have_checked_bodies` | 228.4s |
| `test:clicklang::rust_import adler2_helpers::charon_adler2_small_batch_compute_tools_recheck_original_contract` | 224.7s |
| `test:clicklang::compiler_import pinned_zlib_stream_matches_checked_shared_specification_offline` | 223.4s |
| `test:clicklang::compiler_import pinned_zlib_seeded_batch_lemmas_have_checked_bodies` | 200.3s |
| `test:clicklang::compiler_import pinned_zlib_repeated_blocks_match_checked_shared_specification_offline` | 182.1s |
| `test:clicklang::compiler_import pinned_zlib_full_stream_lemmas_have_checked_bodies` | 161.2s |
| `test:clicklang::compiler_import pinned_zlib_nmax_batch_matches_checked_shared_specification_offline` | 140.9s |
| `test:clicklang::compiler_import pinned_zlib_sixteen_block_matches_checked_shared_specification_offline` | 140.8s |

