A proof that opens a resource with `let { data: d, start: a, end: e } = unfold(r);` holds facts about `d[a..e]` and `d[a]`. Click could not write those facts back as source, although the syntax exists:

| Fact | Before | After |
| --- | --- | --- |
| range | no source form: `viewable((((char *)d + a * 4) as (uint8 *))[0..(e - a) * 4])` | `viewable(memory(r.data[a..e]))` |
| cell | no source form: `*(int32 *)((char *)d + a * 4) == value` | `load<int32>((r.data + a)) == value` |

The raiser named a resource's pointer field only at offset zero. It now looks the field up by the variable the address is based on, and writes the displacement as the range's start or the element index. This is one keyed lookup, only while raising. Lowering is unchanged, and a miss keeps the reason already reported.

This removes the 26 raise-lower failures that #7877's rewritten proofs introduced.

Limit: a field that points to a struct still has no range form, because the kernel type does not say which struct, so the element width is unknown.

## Checks

Run at 985b124f81 (this commit on master ecbb36261e):

- Gate: 11,004 + 5 tests pass. It took 29 minutes on a 4-core machine with one build job, over the ten-minute budget.
- Clippy passes with `clippy::needless_borrows_for_generic_args` allowed, because master has an existing error for it.
- Unit and scaling tests, including nightly ones: 12,456 of 12,459 pass. The 3 failures also occur without this change:
  - `nested_enum_match_keeps_the_projection_until_its_last_test` and `verified_output_frame_rule_expands_without_geometry_discovery` fail on master 898577e244.
  - `observing_one_composite_ignores_same_shape_owners`: `click profile` counts the same growing `observe` work on master 898577e244 (984 units with 64 owners).
- Raise-lower audit, whole repository: 90 failing of 178,096, none involving a resource pointer field. On the older master 898577e244, this change left the whole-repository failure list identical (76 of 177,554), and it cleared 26 of the 28 failures in the proofs #7877 rewrote.
- Fact-stability audit, whole repository: 0 failing of 926,979.
- Expansion audit, whole repository in two runs: 4 failures in 3 mdtests that use no resource field. The same counts fail on master 898577e244.

New test: `a_range_and_a_cell_past_a_pointer_field_round_trip`. Not run: the rest of the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
