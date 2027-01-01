# Ordinary C functions that compare two pointers

Each folder under `programs/` holds a correct C function `t.c` and the contract
a normal author would write, `t.click`. All verify on master 1f5db0d5a8. They
compile with gcc 13.3 and clang 18.1; they were not run.

The table compares bb58d28ede, which requires both pointers of a comparison to
be live, one to be null, one block, or a fact that decides it. For each
function that it refuses:

- `light.click` adds `requires p == q or address(p) != address(q);` and nothing
  else;
- `full.click` adds `views` of both objects, or only proof lines where the
  contract already holds them.

A `views` clause beside an `owns` clause says that the two objects are separate.
"Too strong" marks the two functions where this rules out the case they test
for: the added view cannot be the owned object, so the answer "equal" becomes
impossible. Use the light clause there.

The light clause costs callers something: one that owns both objects must
write two proof lines (`separate`, then `address(p) != address(q)`).

"yes" means the file verifies on both commits. "-" and "not included" mean that no such file is in the folder. The set
shows which shapes are affected, not how often real code has them.

| Function | bb58d28ede | light clause | views or proof lines |
|---|---|---|---|
| at_end | lost | yes | yes |
| at_end_field | lost | yes | yes |
| at_end_len | kept | - | - |
| cached | lost | yes | not included |
| callback_ctx | lost | yes | yes |
| callee_cmp | kept | - | - |
| circular_empty | lost | yes | yes |
| copy_struct_self | lost | yes | yes |
| copy_struct_self_owned | kept | - | - |
| double_free_check | lost | yes | yes, but too strong |
| end_len_const | kept | - | - |
| field_eq_null_ok | lost | yes | yes |
| field_eq_param | lost | yes | yes |
| free_head_is | lost | yes | yes |
| free_head_list | lost | - | yes |
| func_result | lost | - | not included |
| global_static | lost | - | yes |
| head_in_list_bare | lost | yes | yes, but too strong |
| klist_add_dup | kept | - | - |
| klist_del_check | lost | yes | yes |
| klist_del_check_wf | kept | - | - |
| klist_empty | lost | yes | not included |
| klist_empty_linked | lost | yes | yes |
| klist_init_then_empty | kept | - | - |
| klist_is_first | lost | yes | yes |
| klist_is_head | kept | - | - |
| klist_is_last | lost | yes | yes |
| klist_singular | lost | yes | yes |
| local_buf | lost | - | yes |
| memcpy_same | lost | yes | yes |
| memmove_dir | kept | - | - |
| memmove_dir_len | kept | - | - |
| new_vs_owned | kept | - | - |
| next_is_self | lost | - | yes |
| overlap_int | kept | - | - |
| overlap_int_bare | kept | - | - |
| parent_child | lost | yes | yes |
| parent_step | lost | yes | yes |
| parent_step_null_stop | kept | - | - |
| parent_walk_2 | lost | yes | yes |
| pool_member | lost | - | not included |
| ptr_diff | kept | - | - |
| queue_last | lost | yes | yes |
| queue_last_owned | lost | yes | yes |
| rb_change_child | lost | yes | yes |
| rb_change_child_wf | kept | - | - |
| rb_empty_node | kept | - | - |
| rb_empty_node_ptr | lost | yes | yes |
| rb_is_left | lost | yes | yes |
| rb_root_check | lost | yes | yes |
| rb_sibling | lost | yes | yes |
| rb_sibling_owned | kept | - | - |
| remove_head | lost | yes | yes |
| remove_head_list | lost | yes | yes |
| replace_child | lost | yes | yes |
| ring_advance | lost | - | not included |
| ring_empty | lost | yes | yes |
| ring_empty_inv | lost | yes | not included |
| ring_index_ptr | kept | - | - |
| ring_wrap_index | kept | - | - |
| room_left | lost | yes | yes |
| room_left_same | lost | yes | not included |
| same_node_list | lost | yes | yes |
| same_owned | kept | - | - |
| same_param | lost | yes | yes |
| search_half | kept | - | - |
| search_index | lost | - | not included |
| self_assign | kept | - | - |
| self_assign_alias | kept | - | - |
| self_assign_rec | kept | - | - |
| sentinel_one | lost | yes | yes |
| slow_fast | lost | yes | yes |
| small_buf | lost | yes | yes |
| sort_by_address | kept | - | - |
| static_sentinel | lost | - | yes |
| strend | kept | - | - |
| swap_same | kept | - | - |
| switch_ptr | kept | - | - |
| two_new | kept | - | - |
