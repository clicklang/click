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
