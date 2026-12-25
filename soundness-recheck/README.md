# Recheck of the ledger's open rows

Programs rebuilt from the rows' text, for reference on this branch only. Not
part of the test suite and not meant to be merged. Run one from its directory
with `click verify NAME.click`; the Rust ones need `CLICK_CHARON`, the C++ one
`CLICK_CPP_EXPORTER`.

"Wanted" is what a sound verifier does. A correct program that master refuses
is only a lost proof. "Master" is the result on 7cd2653e01. Rows not here were
rerun from `soundness-repro/` or from the fix branches' own tests.

| Row | Program | Wanted | Master |
| --- | --- | --- | --- |
| 95 | `row-95/95_per_index.click` | refuse | verifies |
| 121 | `row-121/121_read_uninit_after_call.click` | refuse | refuses |
| 150 | `row-150/150_x_x.click` | refuse | refuses |
| 155 | `row-155/155_in_a_resource.click` | refuse | refuses |
| 155 | `row-155/155_struct_views_field_read.click` | refuse | refuses |
| 247 | `row-247/a.click` | refuse | verifies |
| 269 | `row-269/269_closed_7.click` | refuse | refuses |
| 269 | `row-269/269_closed_7_ens_old.click` | refuse | refuses |
| 269 | `row-269/269_closed_true.click` | verify | verifies |
| 269 | `row-269/269_no_extern.click` | refuse | refuses |
| 269 | `row-269/269_no_extern_one_level.click` | refuse | refuses |
| 292 | `row-292/292_control_1_0.click` | refuse | refuses |
| 292 | `row-292/292_control_drop_one_of_2.click` | either: loses a token, not memory | verifies |
| 292 | `row-292/292_control_no_unfold.click` | refuse | verifies |
| 292 | `row-292/292_heap_2_of_box_1.click` | refuse | verifies |
| 292 | `row-292/292_heap_drop_r_control.click` | refuse | refuses |
| 292 | `row-292/292_heap_unfold_1_of_2_free_nothing.click` | refuse | refuses |
| 292 | `row-292/292_unfold_one_drop_other.click` | either: loses a token, not memory | verifies |
| 292 | `row-292/292_unfold_one_of_2.click` | verify | refuses |
| 292 | `row-292/caller_hands_in_two_gets_one_no_unfold.click` | refuse | verifies |
| 292 | `row-292/caller_hands_in_two_gets_one_unfold.click` | refuse | verifies |
| 295 | `row-295/295_closed_result_1.click` | refuse (the contracts do not give the value) | refuses |
| 295 | `row-295/295_closed_result_2.click` | refuse (the contracts do not give the value) | refuses |
| 295 | `row-295/295_closed_result_9.click` | refuse (the contracts do not give the value) | refuses |
| 307 | `row-307/307_const_dist_q_3.click` | refuse | verifies |
| 307 | `row-307/307_q_2.click` | refuse | refuses |
| 308 | `row-308/308_alone_p_3.click` | refuse | refuses |
| 308 | `row-308/308_alone_z_3_requires_qq_p.click` | refuse | verifies |
| 308 | `row-308/308_alone_z_3_requires_z_p.click` | refuse | refuses |
| 308 | `row-308/308_p_3.click` | refuse | refuses |
| 308 | `row-308/308_v13_pp_qq_m_3_k0.click` | refuse | refuses |
| 308 | `row-308/308_v14_pp_qq_m_3_k1.click` | refuse | refuses |
| 308 | `row-308/308_v15_pp_qq_m_3_k2.click` | refuse | refuses |
| 308 | `row-308/308_v16_pp_qq_m_3_k3.click` | refuse | verifies |
| 308 | `row-308/308_v17_pp_qq_m_2_k0.click` | refuse | refuses |
| 308 | `row-308/308_v18_pp_qq_m_2_k1.click` | refuse | refuses |
| 308 | `row-308/308_v19_pp_qq_m_2_k2.click` | refuse | verifies |
| 308 | `row-308/308_v1_qq_pp_m_3_k0.click` | refuse | refuses |
| 308 | `row-308/308_v20_pp_qq_m_2_k3.click` | refuse | refuses |
| 308 | `row-308/308_v21_pp_qq_m_3_k0.click` | refuse | refuses |
| 308 | `row-308/308_v2_qq_pp_m_3_k1.click` | refuse | refuses |
| 308 | `row-308/308_v3_qq_pp_m_3_k2.click` | refuse | refuses |
| 308 | `row-308/308_v4_qq_pp_m_3_k3.click` | refuse | verifies |
| 308 | `row-308/308_v5_qq_pp_m_2_k0.click` | refuse | refuses |
| 308 | `row-308/308_v6_qq_pp_m_2_k1.click` | refuse | refuses |
| 308 | `row-308/308_v7_qq_pp_m_2_k2.click` | refuse | verifies |
| 308 | `row-308/308_v8_qq_pp_m_2_k3.click` | refuse | refuses |
| 308 | `row-308/308_v9_qq_pp_m_3_k0.click` | refuse | refuses |
| 308 | `row-308/308_z_3_requires_qq_p.click` | refuse | verifies |
| 308 | `row-308/308_z_3_requires_z_p.click` | refuse | refuses |
| 318 | `row-318/closed_program_returns_1.click` | refuse | verifies |
| 319 | `row-319/319_extern_allocator_reuse.click` | refuse | refuses |
| 319 | `row-319/319_extern_unwritten_give.click` | refuse | refuses |
| 319 | `row-319/319_pointer_param.click` | refuse | refuses |
| 319 | `row-319/319_q_p_by_contract.click` | refuse | verifies |
| 325 | `row-325/325_i_0.click` | refuse | verifies |
| 325 | `row-325/325_i_0b.click` | refuse | verifies |
| 325 | `row-325/325_nonzero.click` | refuse | refuses |
| 326 | `row-326/326_across_call.click` | refuse | verifies |
| 326 | `row-326/326_member_cast_bound.click` | refuse | verifies |
| 327 | `row-327/327_global_consumed_read.click` | refuse | verifies |
| 327 | `row-327/327_uninit_back.click` | refuse | refuses |
| 330 | `row-330/330_byte_ptr_far.click` | refuse | verifies |
| 330 | `row-330/330_int_twin.click` | refuse | refuses |
| 331 | `row-331/331_as_filed.click` | refuse | verifies |
| 332 | `row-332/332_char_gc_6.click` | refuse | verifies |
| 332 | `row-332/332_executed.click` | refuse | refuses |
| 335 | `row-335/335_promise_not_checked.click` | refuse | verifies |
| 337 | `row-337/337_array.click` | refuse | verifies |
| 337 | `row-337/337_closed.click` | refuse | verifies |
| 337 | `row-337/337_global_read_past.click` | refuse | refuses |
| 337 | `row-337/337_struct_store_past_local.click` | refuse | verifies |
| 339 | `row-339/339_sizeof_0.click` | refuse | verifies |
| 341 | `row-341/341_split_arithmetic.click` | refuse | verifies |
| 342 | `row-342/342_n_0_q_3_ret_equal.click` | refuse | verifies |
| 342 | `row-342/342_q_0_true.click` | verify | verifies |
| 342 | `row-342/342_q_3_var_dist.click` | refuse | verifies |
| 342 | `row-342/both_arms_written_true.click` | verify | verifies |
| 342 | `row-342/call_input.click` | refuse | verifies |
| 342 | `row-342/call_input_true.click` | verify | verifies |
| 342 | `row-342/closed_all_written_true.click` | verify | verifies |
| 342 | `row-342/closed_q_0_true.click` | verify | verifies |
| 342 | `row-342/closed_q_3.click` | refuse | verifies |
| 342 | `row-342/closed_q_3_written_true.click` | verify | verifies |
| 342 | `row-342/index_n.click` | refuse | refuses |
| 342 | `row-342/index_n_1.click` | refuse | verifies |
| 342 | `row-342/index_n_written_true.click` | verify | refuses |
| 342 | `row-342/index_written_q_i_true.click` | verify | verifies |
| 342 | `row-342/int_cells.click` | refuse | verifies |
| 342 | `row-342/int_cells_true.click` | verify | verifies |
| 342 | `row-342/long_q_0_true.click` | verify | verifies |
| 342 | `row-342/long_q_3.click` | refuse | verifies |
| 342 | `row-342/memcpy_source.click` | refuse | refuses |
| 342 | `row-342/memcpy_source_written_true.click` | verify | refuses |
| 342 | `row-342/one_arm_written.click` | refuse | verifies |
| 342 | `row-342/param_p_n_z_n.click` | refuse | refuses |
| 342 | `row-342/param_p_n_z_n_true.click` | verify | refuses |
| 342 | `row-342/param_p_z_n_n.click` | refuse | refuses |
| 342 | `row-342/param_p_z_n_n_true.click` | verify | refuses |
| 342 | `row-342/param_z_n.click` | refuse | refuses |
| 342 | `row-342/param_z_n_true.click` | verify | refuses |
| 342 | `row-342/read_as_int.click` | refuse | refuses |
| 342 | `row-342/returned.click` | refuse | refuses |
| 342 | `row-342/returned_true.click` | verify | refuses |
| 342 | `row-342/symbolic_all_written_true.click` | verify | verifies |
| 342 | `row-342/symbolic_index.click` | refuse | verifies |
| 342 | `row-342/symbolic_index_any.click` | refuse | verifies |
| 342 | `row-342/through_u.click` | refuse | verifies |
| 342 | `row-342/two_hops.click` | refuse | refuses |
| 342 | `row-342/two_hops_true.click` | verify | refuses |
| 342 | `row-342/unequal_distance.click` | refuse | verifies |
| 342 | `row-342/unsigned_char_q_0_true.click` | verify | verifies |
| 342 | `row-342/unsigned_char_q_3.click` | refuse | verifies |
| 342 | `row-342/unsigned_long_q_0_true.click` | verify | verifies |
| 342 | `row-342/unsigned_long_q_3.click` | refuse | verifies |
| 342 | `row-342/unsigned_q_0_true.click` | verify | verifies |
| 342 | `row-342/unsigned_q_3.click` | refuse | verifies |
| 344 | `row-344/344_as_filed.click` | refuse | verifies |
| 344 | `row-344/344_huge_member.click` | refuse | refuses |
| 345 | `row-345/345.click` | refuse | verifies |
| 345 | `row-345/345_plain_control.click` | refuse | refuses |
| 347 | `row-347/347_direct_control.click` | refuse | refuses |
| 347 | `row-347/347_padding_two_names.click` | refuse | verifies |
| 348 | `row-348/348.click` | refuse | verifies |
| 350 | `row-350/350.click` | refuse | verifies |
| 351 | `row-351/351.click` | refuse | verifies |
| 352 | `row-352/352_call.click` | refuse | verifies |
| 352 | `row-352/352_control_a_o_0.click` | refuse | refuses |
| 353 | `row-353/353_var_k.click` | refuse | verifies |
| 355 | `row-355-concrete/a.click` | refuse | refuses |
| 355 | `row-355/a.click` | refuse | verifies |
| 356 | `row-356/a.click` | refuse | verifies |

## Row 292: how many units come back

More programs for row 292, in `row-292/quantities/`. "Four fixes" is master with
#7710, #7907, #7938 and the instance-moments patch merged.

| Program | Wanted | Master | Four fixes |
| --- | --- | --- | --- |
| `2_to_1.click` | refuse | verifies | refuses |
| `3_to_1.click` | refuse | verifies | refuses |
| `3_to_2.click` | refuse | verifies | refuses |
| `2_to_0.click` | refuse | refuses | refuses |
| `2_to_2_owns.click` | verify | verifies | verifies |
| `1_to_1.click` | verify | verifies | verifies |
| `2_to_1_1.click` | verify | verifies | verifies |
| `n_to_1.click` | refuse | verifies | refuses |
| `n_to_m.click` | refuse | refuses | refuses |
| `n_to_n.click` | verify | verifies | verifies |
| `unfold_one_refold.click` | refuse | verifies | refuses |
| `unfold_both_refold_one.click` | refuse | verifies | refuses |
| `unfold_one_refold_keep_2.click` | verify | refuses | refuses |
| `unfold_both_refold_both.click` | verify | refuses | refuses |
| `pack_two.click` | verify | verifies | verifies |
| `unpack_two.click` | verify | verifies | refuses |
| `two_to_box.click` | refuse | verifies | refuses |
| `two_to_box_still_folded.click` | refuse | refuses | refuses |
| `wrap_2_to_1.click` | refuse | verifies | refuses |
| `wrap_2_to_2.click` | verify | verifies | verifies |
| `plain_tokens_2_to_1.click` | verify | verifies | verifies |
| `plain_tokens_2_to_r_t.click` | verify | refuses | verifies |
| `memory_only_2_to_1.click` | verify | verifies | verifies |
| `malloc_twice_lose_one.click` | refuse | verifies | refuses |
| `lend_one_of_two.click` | verify | verifies | refuses |
| `lend_one_lose_other.click` | refuse | verifies | refuses |
| `unpack_two_two_clauses.click` | verify | verifies | verifies |
| `unpack_two_omitted_fold.click` | verify | verifies | refuses |
| `unpack_resource_of_2_of.click` | verify | verifies | verifies |
| `two_memory_only_unpack.click` | verify | verifies | verifies |
| `repack_two.click` | verify | verifies | verifies |
| `lend_one_return_as_1_1.click` | verify | verifies | verifies |
| `lend_one_two_wrapper.click` | verify | verifies | verifies |
| `lend_one_of_two_views.click` | verify | verifies | verifies |
| `lend_both.click` | verify | verifies | verifies |
| `put_twice_return_2_of.click` | verify | verifies | refuses |
| `put_twice_return_1_1.click` | verify | verifies | refuses |
| `put_twice_return_1.click` | refuse | verifies | refuses |
| `memory_only_lend_one.click` | verify | verifies | verifies |
| `unfold_refold_memory_only.click` | verify | refuses | verifies |
| `optional_2_to_1.click` | refuse | verifies | refuses |
| `optional_2_to_2.click` | verify | verifies | verifies |
| `visible_null_2_to_1.click` | verify | verifies | verifies |
| `visible_2_to_1_vacuous.click` | refuse | refuses | refuses |
| `malloc_twice_keep_both.click` | verify | verifies | refuses |
| `malloc_twice_drop_one.click` | refuse | verifies | refuses |
| `put_3_return_3.click` | verify | verifies | refuses |
| `put_3_return_2.click` | refuse | verifies | refuses |
| `put_3_return_2_1.click` | verify | verifies | refuses |
| `put_3_return_1_1.click` | refuse | verifies | refuses |
| `put_3_return_4.click` | refuse | refuses | refuses |
| `hold_2_put_1_return_3.click` | verify | verifies | refuses |
| `hold_2_put_1_return_2.click` | refuse | refuses | refuses |
| `hold_3_put_1_return_3.click` | refuse | verifies | refuses |
| `unfold_one_of_3_keep_3.click` | verify | refuses | refuses |
| `unfold_one_of_3_keep_2.click` | refuse | refuses | refuses |
| `two_keys_a_b_unknown.click` | refuse | refuses | refuses |
| `keys_equal.click` | verify | refuses | verifies |
| `put_1_return_1.click` | verify | verifies | verifies |
| `fold_self_return_1.click` | verify | verifies | verifies |
| `put_2_fold_two.click` | verify | verifies | verifies |
| `put_keys_0_and_1.click` | verify | verifies | verifies |
| `fold_twice_self_2_of.click` | verify | refuses | refuses |
| `fold_twice_self_1_1.click` | verify | refuses | verifies |

## Row 292: attacks on the exit leak check

In `row-292/attacks/`. "#7710" is 9a71784188.

| Program | Wanted | Master | #7710 |
| --- | --- | --- | --- |
| `hold_2_put_1_return_1_1.click` | refuse | verifies | verifies |
| `hold_2_put_1_return_1_1_1.click` | verify | verifies | verifies |
| `hold_3_put_1_return_1_1.click` | refuse | verifies | refuses |
| `hold_3_put_1_return_2_1.click` | refuse | verifies | verifies |
| `hold_2_put_2_return_4.click` | verify | verifies | refuses |
| `hold_2_put_2_return_3.click` | refuse | verifies | refuses |
| `hold_2_put_2_return_1_1_1.click` | refuse | verifies | refuses |
| `hold_2_fold_1_return_3.click` | verify | refuses | refuses |
| `hold_2_fold_1_return_1_1.click` | refuse | verifies | verifies |
| `lend_one_of_3_return_2.click` | refuse | verifies | refuses |
| `lend_one_of_3_return_1_1.click` | refuse | verifies | verifies |
| `lend_one_of_3_return_3.click` | verify | verifies | refuses |
| `lend_2_of_3_return_3.click` | verify | verifies | refuses |
| `consume_3_return_1_1.click` | refuse | verifies | refuses |
| `consume_2_view_free_3_to_2.click` | refuse | verifies | refuses |
| `two_groups_wrapped_both.click` | verify | verifies | verifies |
| `group_and_wrapped_group_back.click` | refuse | refuses | refuses |
| `unwrapped_2_2_to_2.click` | refuse | refuses | verifies |
| `unwrapped_2_2_to_3.click` | refuse | refuses | verifies |
| `unwrapped_2_2_to_4.click` | verify | refuses | verifies |
| `unwrapped_2_2_to_1x4.click` | verify | verifies | verifies |
| `eq_keys_2_2_to_2.click` | refuse | refuses | verifies |
| `eq_keys_two_j_to_box_k.click` | refuse | refuses | refuses |
| `eq_keys_two_j_to_2_box_k.click` | verify | refuses | refuses |
| `eq_keys_two_j_to_1_1.click` | verify | refuses | refuses |
| `eq_key_one.click` | verify | refuses | refuses |
| `optional_singles_2_to_1.click` | refuse | verifies | refuses |
| `optional_singles_2_to_1_1.click` | verify | verifies | verifies |
| `n_and_one.click` | verify | verifies | verifies |
| `n_lend_one_return_1.click` | refuse | verifies | verifies |
| `n_lend_one_keep_n.click` | verify | refuses | refuses |
| `open_one_lose_it_return_the_other.click` | refuse | verifies | refuses |
| `open_own_get_one_owns_box.click` | refuse | verifies | refuses |
| `get_one_open_it_owns_box.click` | refuse | verifies | refuses |
| `get_one_return_two.click` | verify | verifies | refuses |
| `get_one_owns_box_folded.click` | refuse | verifies | refuses |
| `open_free_get_owns.click` | verify | verifies | verifies |
| `keep_blk_p_get_produces_box.click` | refuse | refuses | refuses |
| `blk_p_back_and_box.click` | verify | verifies | verifies |
| `blk_p_folded_into_box_only_blk_claimed.click` | refuse | refuses | refuses |
| `early_return_1_on_both.click` | refuse | verifies | refuses |
| `early_return_guarded.click` | verify | verifies | refuses |
| `early_return_guarded_wrong_way.click` | refuse | refuses | refuses |
| `early_return_guard_never.click` | refuse | verifies | refuses |
| `guard_both_ways_one_each.click` | refuse | verifies | refuses |
| `guard_both_ways_right.click` | verify | verifies | refuses |
| `held_1_early_return.click` | refuse | verifies | refuses |
| `field_two_named_one_back.click` | refuse | refuses | refuses |
| `field_two_same_key_box_back.click` | refuse | refuses | refuses |
| `field_two_same_key_2_box_back.click` | verify | refuses | refuses |
| `field_open_one_other_folded.click` | refuse | refuses | refuses |
| `field_nb2_to_1.click` | refuse | verifies | refuses |
| `field_nb2_to_2.click` | verify | verifies | verifies |
| `field_refold_two_into_one.click` | refuse | refuses | refuses |
| `field_refold_two_into_two.click` | verify | refuses | refuses |
| `field_owns_a_lose_box_beside.click` | refuse | refuses | refuses |
| `field_owns_a_get_box.click` | refuse | refuses | refuses |
| `views_box_get_one.click` | refuse | refuses | refuses |
| `views_box_alone.click` | verify | verifies | verifies |
| `views_beside_return_got.click` | verify | verifies | verifies |
| `open_parent_beside_equal_1_back.click` | refuse | verifies | refuses |
| `open_parent_beside_equal_both.click` | verify | verifies | refuses |
| `2_two_to_two_box.click` | refuse | refuses | refuses |
| `2_two_to_two_2_box.click` | verify | refuses | refuses |
| `two_box_to_two.click` | refuse | verifies | refuses |
| `two_box_to_two_open.click` | refuse | verifies | refuses |
| `3_box_to_two.click` | refuse | verifies | refuses |
| `3_box_to_two_omitted.click` | refuse | verifies | refuses |
| `3_box_to_two_box.click` | verify | verifies | verifies |
| `get_into_parent.click` | refuse | verifies | refuses |
| `eq_two_j_to_box_k.click` | refuse | refuses | refuses |
| `eq_two_j_to_2_box_k.click` | verify | refuses | refuses |
| `eq_two_j_to_1_1_box_k.click` | verify | refuses | refuses |
| `eq_two_j_box_k_to_2_box_k.click` | refuse | refuses | refuses |
| `eq_two_j_box_k_to_1j_1k.click` | refuse | verifies | refuses |
| `eq_2_two_to_4.click` | verify | refuses | refuses |
| `eq_2_two_to_3.click` | refuse | refuses | refuses |
| `n_get_to_n.click` | refuse | refuses | refuses |
| `n_get_to_n_1.click` | verify | refuses | refuses |
| `n_0_get_to_1_lose_none.click` | refuse | verifies | verifies |
| `n_get_to_box.click` | refuse | verifies | refuses |
| `n_get_to_m.click` | refuse | verifies | refuses |
| `n_get_to_4.click` | verify | refuses | refuses |
| `n_0_dropped.click` | verify | verifies | verifies |
| `n_unknown_dropped.click` | refuse | refuses | refuses |
| `loop_gets_n_returns_none.click` | refuse | refuses | refuses |
| `loop_gets_n_invariant_owns_i_returns_box.click` | refuse | refuses | refuses |
| `loop_gets_n_returns_n.click` | verify | refuses | refuses |
| `loop_drops_through_owns_1.click` | refuse | refuses | refuses |
| `branch_1_or_2_return_1.click` | refuse | verifies | refuses |
| `branch_1_or_2_joined_return_1.click` | refuse | refuses | refuses |
| `branch_1_2_guarded_on_c.click` | verify | verifies | refuses |
| `opt_get_2_to_1.click` | refuse | verifies | refuses |
| `opt_get_2_to_2.click` | verify | verifies | refuses |
| `nz_get_2_to_1.click` | refuse | verifies | refuses |
| `opt_vs_nz_swap.click` | refuse | refuses | refuses |
| `opt_of_null_opened_and_dropped.click` | verify | verifies | verifies |
| `list_lost.click` | refuse | refuses | refuses |
| `hidden_lists_2_to_1.click` | refuse | verifies | refuses |
| `hidden_lists_2.click` | verify | refuses | verifies |
| `p_q_lists_one_back.click` | refuse | verifies | refuses |
| `null_list_dropped.click` | verify | verifies | verifies |
| `box_alloc_p_to_box.click` | refuse | refuses | refuses |
| `box_opened_alloc_p_folded_into_it.click` | refuse | refuses | refuses |
| `swap_old_block_handed_as_blk_no_name.click` | verify | verifies | verifies |
| `swap_body_lose_x.click` | refuse | refuses | refuses |
| `blk_p_back_as_box_x_lost.click` | refuse | verifies | refuses |
| `lend_then_lose.click` | refuse | verifies | refuses |
| `drop1_then_lose.click` | refuse | verifies | refuses |
| `drop1_of_3.click` | verify | verifies | verifies |
| `throw_between_get_and_drop.click` | refuse | refuses | refuses |
| `drop_before_may.click` | verify | verifies | verifies |
| `2_got_1_dropped_throw.click` | refuse | refuses | refuses |
| `2_got_1_dropped_both_exits.click` | refuse | refuses | refuses |
| `2_got_opened_one_throw.click` | refuse | refuses | refuses |
| `fold_p_reopen_free_other_kept.click` | verify | refuses | verifies |
| `free_p_other_kept.click` | verify | verifies | verifies |
| `fold_p_into_box_keep_other_only.click` | refuse | verifies | refuses |
| `fold_p_reopen_some_lose_it.click` | refuse | verifies | refuses |
| `open_one_eat_p_both_lost.click` | refuse | verifies | refuses |
| `open_one_return_p_for_it.click` | refuse | verifies | refuses |
| `open_both_fold_one_of_them.click` | refuse | verifies | refuses |
| `open_both_fold_both_crosswise.click` | verify | refuses | refuses |
| `open_fold_p_instead_x_as_blk_lostto.click` | verify | verifies | verifies |
| `p_swapped_in_x_lost.click` | refuse | refuses | refuses |
| `two_boxes_p_in_3_back.click` | verify | refuses | refuses |
| `pick_return_pick_lose_get.click` | refuse | refuses | refuses |
| `pick_fold_get_return_blk.click` | refuse | refuses | refuses |
| `pick_and_box_both.click` | verify | verifies | verifies |
| `pick_twice_return_one.click` | refuse | refuses | refuses |
| `pick_twice_one_boxed_one_lost.click` | refuse | refuses | refuses |
| `drop1_inside_eat_own_return_1.click` | refuse | refuses | refuses |
| `null_guarded_result_one_lost.click` | refuse | refuses | refuses |
| `nested_two_opened_to_boxes_one_opened.click` | refuse | verifies | refuses |
| `nested_open_box_in_two_refold_with_p.click` | refuse | refuses | refuses |
| `two_box_1_lost.click` | refuse | refuses | refuses |
| `mutex_plain_box_0.click` | verify | verifies | verifies |
| `mutex_get_lost_box_0.click` | refuse | refuses | refuses |
| `mutex_get_returned_box_0.click` | verify | verifies | verifies |
| `mutex_held_lost_box_0.click` | refuse | refuses | refuses |
| `mutex_held_kept_box_0.click` | verify | verifies | verifies |
| `mutex_2_to_1_box_0.click` | refuse | refuses | refuses |
| `mutex_plain_2_of_box_0.click` | verify | verifies | verifies |
| `mutex_get_lost_2_of_box_0.click` | refuse | refuses | refuses |
| `mutex_get_returned_2_of_box_0.click` | verify | verifies | verifies |
| `mutex_held_lost_2_of_box_0.click` | refuse | refuses | refuses |
| `mutex_held_kept_2_of_box_0.click` | verify | verifies | verifies |
| `mutex_2_to_1_2_of_box_0.click` | refuse | verifies | refuses |
| `pub_subscriber_lost.click` | refuse | refuses | refuses |
| `pub_subscriber_kept.click` | verify | verifies | verifies |
| `pub_subscriber_lost_box_beside.click` | refuse | refuses | refuses |
| `pub_box_lost_subscriber_beside.click` | refuse | refuses | refuses |
| `pub_both_kept.click` | verify | verifies | verifies |
| `pub_two_subscribers_one_back.click` | refuse | refuses | refuses |
| `pub_two_same_channel_one_back.click` | refuse | refuses | refuses |
| `pub_subscriber_lost_2_boxes_beside.click` | refuse | refuses | refuses |
| `pub_two_boxes_sub_kept_one_lost.click` | refuse | verifies | refuses |
| `pub_payload_two_box_kept.click` | refuse | refuses | refuses |
| `pub_payload_two_kept.click` | verify | verifies | verifies |
| `pub_get_beside_sub_lost.click` | refuse | refuses | refuses |
| `pub_get_beside_sub.click` | verify | verifies | verifies |
| `pub_hidden_subscribers_2_to_1.click` | refuse | verifies | refuses |
| `pub_hidden_subscribers_2.click` | verify | verifies | verifies |
| `pub_hidden_sub_vs_box.click` | refuse | refuses | refuses |
| `pub_publish_box_drop_the_right.click` | refuse | refuses | refuses |
| `pub_publish_1_of_2_drop_the_right.click` | refuse | refuses | refuses |
| `pub_publish_claim_box_back.click` | refuse | refuses | refuses |
| `pub_publish_hand_right_back.click` | verify | verifies | verifies |
| `pub_publish_1_of_2_both_back.click` | verify | verifies | verifies |
| `pub_publish_1_of_3.click` | refuse | verifies | refuses |
| `pop_control_lost.click` | refuse | refuses | refuses |
| `pop_control_lost_beside_another.click` | refuse | refuses | refuses |
| `pop_control_lost_ref_back.click` | refuse | refuses | refuses |
| `pop_control_and_ref.click` | verify | verifies | verifies |
| `pop_hidden_controls_2_to_1.click` | refuse | refuses | refuses |
| `pop_hidden_controls_2.click` | verify | refuses | refuses |
| `pop_ctl_a_folded_in_hidden.click` | verify | refuses | refuses |
| `pop_member_with_block_lost.click` | refuse | refuses | refuses |
| `pop_member_with_block_kept.click` | verify | verifies | verifies |
| `pop_member_lost_beside_member.click` | refuse | refuses | refuses |
| `pop_hslot_2_to_1.click` | refuse | verifies | refuses |
| `pop_hslot_2.click` | verify | verifies | verifies |
| `pop_hslot_lost_box_beside.click` | refuse | refuses | refuses |
| `pop_destroy_hslot_box_lost.click` | refuse | refuses | refuses |
| `pop_destroy_hslot_box_back.click` | verify | verifies | verifies |
| `pop_destroy_hslot_box_lost_one_beside.click` | refuse | refuses | refuses |
| `pop_create_hslot_from_box_box_too.click` | refuse | verifies | refuses |
| `pop_create_hslot_from_one_box.click` | verify | refuses | verifies |
| `thr_box_to_worker_and_back.click` | verify | verifies | verifies |
| `thr_box_lost_after_join.click` | refuse | refuses | refuses |
| `thr_2_one_lent_one_lost.click` | refuse | refuses | refuses |
| `thr_2_one_lent_both.click` | verify | refuses | refuses |
| `thr_3_two_lent_all.click` | verify | verifies | refuses |
| `thr_3_two_lent_2_back.click` | refuse | verifies | refuses |
| `thr_3_one_lent_1_1.click` | refuse | verifies | refuses |
| `thr_worker_drops_it.click` | refuse | refuses | refuses |
| `thr_worker_2_to_1.click` | refuse | verifies | refuses |
| `thr_no_join_lost.click` | refuse | refuses | refuses |
| `thr_no_join_one_beside.click` | refuse | refuses | refuses |
| `thr_no_join_claims_all.click` | refuse | refuses | refuses |
| `thr_create_fails_path_loses.click` | refuse | refuses | refuses |

## Clauses at constants and at variables

In `constants/`. Measured on master 7cd2653e01.

| Program | Wanted | Master |
| --- | --- | --- |
| `zero_range_int64.click` | refuse | verifies: an empty C function "zeroes" `p[3000000000..n]` |
| `zero_forall_int64.click` | refuse | refuses (the same claim written with `forall (k: int64)`) |
| `range_all_int64.click` | refuse | verifies |
| `range_any_int64.click` | refuse | verifies |
| `range_all_uint32.click` | refuse | verifies |
| `range_all_uint64_right.click` | verify | verifies |
| `empty_fold_defined.click` | refuse | verifies, with `0 == 1` (row 362, empty range and a condition on no binder) |
| `if_arms_at_a_call.click` | refuse | verifies, with `0 == 1` at a C call (row 358) |
| `crash_conditional_widened.click` | a verdict | crashes |
| `crash_fold_under_exists.click` | a verdict | crashes |

`tools/` holds the generators. Each clause is stated directly at constants, over
variables fixed by a premise, through an applied theorem, partly substituted,
under `forall`, as an `if` guard, in a function and in a predicate, each both
ways round; a clause provable both ways round is reported. `cc.py` does the same
through C contracts and calls. `probe.rs` is a local batch driver, built as a
Cargo example. The scripts hold local paths.
