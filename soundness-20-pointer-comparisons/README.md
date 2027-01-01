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

## Callers of the light clause

`callers/` has one program per way of calling a function whose contract has
the light clause. The second column is what bb58d28ede does today with no
proof lines. None of the contracts makes a false claim.

Two live pointers with one address need not be one pointer, so "both live" does
not prove the light clause: a pointer to a struct's first member has narrower
bounds than a byte view of the struct, and compilers merge equal string
literals. It does follow from `separate`, which holds when one object is owned.

| Caller | Today | Light clause |
|---|---|---|
| owns-both-ints | refused | could be proved |
| views-both-ints | refused | undecided, may be one object |
| owns-both-structs | refused | could be proved |
| node-and-its-next-owned | refused | could be proved |
| two-locals | refused | could be proved |
| two-mallocs | refused | could be proved |
| same-array-a-i-a-j | refused | could be proved |
| null-literal | accepted | could be proved |
| same-pointer-twice | accepted | could be proved |
| passes-its-own-clause-on | accepted | could be proved |
| owns-one-other-null-by-requires | accepted | could be proved |
| two-fields-of-one-struct | refused | could be proved |
| same-pointer-by-requires-a-b | accepted | could be proved |
| two-lists-heads-unfolded | refused | could be proved |
| two-lists-heads-folded | refused | could be proved |
| views-both-structs | refused | undecided, may be one object |
| array-element-and-array-end | refused | could be proved |
| owns-one-views-the-other | accepted | could be proved |
| refuse-freed-pointer | refused | must be refused |
| refuse-two-unknown-pointers | refused | must be refused |
| refuse-array-end-and-another-array | refused | must be refused |
| refuse-member-and-whole-struct | refused | must be refused |
| refuse-two-string-literals | refused | must be refused |

## tree_contains

`tree_contains.patch` changes `examples/modeled-binary-tree` without ruling out
a target that is in the tree. It requires that every node of the model is the
target or has another address. It verifies on both commits.

`tree_contains_callers/` proves that requirement for four callers, on both
commits. The proofs need no new Click feature: a tactic that applies itself is
the induction over the owned tree.

| Caller | Target | Proof in the caller | Shared helper lines |
|---|---|---|---|
| `find_out` | outside the tree, readable | one tactic line | 47 |
| `find_root` | the root | three lines | 214, plus `root_id` |
| `find_held` | any node the model holds | one tactic line | 214 |
| `find_leftmost` | found by walking, tree rebuilt | about 20 lines | 316, plus `root_id` |

The helper counts include the lines above them. Without a proof, or with the tactic but no
knowledge of the target, the call is refused.

## Two ways to write the contract

- `requires p == q or address(p) != address(q);` when a pointer may not be
  usable, or when the function owns memory one of them may point into. Works
  in recursive searches. Callers that can only read both must repeat it.
- `views *p; views *q;` when the function only compares or reads both objects
  and owns neither. Callers that can read both owe nothing more, even when
  both point to one object. It refuses null, freed and end pointers, and does
  not fit beside `owns` of memory that holds `*p` or `*q`.
