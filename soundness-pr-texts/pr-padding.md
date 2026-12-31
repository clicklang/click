# Take padding that a copy, a call or a loop pass may leave unwritten as unwritten

A struct assignment may leave the padding of its destination unwritten. Padding that `memset` had cleared was kept as written in several places where it may no longer be, so a proof could read an unwritten byte:

- after a call that owns the struct, also through a folded resource;
- after a loop whose pass assigns, copies over or lends the struct;
- in a local or a heap block, after a struct assignment, a `memcpy` from a struct with unwritten padding, or a call that moves unwritten bytes in.

Such padding now counts as unwritten. A pass that writes the bytes again on every path back to the head keeps them written, through `if`, `switch`, `break` and `continue`. All the ways out of a loop share what any of them left unwritten; before, exits that lent a struct under different names refused the loop.

A call whose contract only views a struct (`views *q`) cannot write it, so it leaves the padding as it was. A clause that owns or consumes the struct, a viewed resource, a call through a pointer and an unknown contract still count.

**Still accepted.** `*a = *b` where the padding of `b` is written leaves the padding of `a` readable, with an unknown value, though the documentation calls it unwritten. No false value follows. `master` accepts it too, except before a `break`, where it refused the loop.

**What it costs a proof.** Of 678 correct generated programs, 22 are gained and 6 lost. Three have a way round. The two kinds of loop to change:

- A loop that owns two structs and calls a function on one of them loses the padding of both. Leave the struct the loop does not change out of its `owns` clauses: `owns two;` in place of `owns one; owns two;`.
- A loop that says `views *a` and copies `*b = *a` loses the padding of `a`. Leave `*a` out of the loop.

Three have none that we found:

- Two have a pass that views one struct and lends another of the same type.
- One clears part of the padding through a pointer to either of two structs.

By the rule, these are refused too:

- A pass that lends a folded resource holding the struct, even only to be viewed. View the struct itself.
- A loop whose first pass always breaks. Add `invariant i == 0;`.
- A struct held in a folded resource across the loop. Keep it unfolded.
- A pass that leaves padding unwritten by `memcpy` over a struct written before the loop. Assign the struct instead.
- Bytes written again inside a C++ `try` do not count as written on every path. No way round is known. This comes from reading the code; no program shows it.

`docs/concepts/memory-model.md` lists all but the first two of these.

**Existing tests changed.** All three are still refused, now where the byte is read:

- `a_loop_body_may_not_copy_over_a_members_written_padding.md` and `a_loop_body_may_not_copy_over_written_padding_through_an_equal_pointer.md`: the loop itself is accepted, and the read after it is refused.
- `a_struct_assignment_from_a_call_changes_padding.md`: the read is refused, not the claim about its value.

```text
Design check
- Part: checking C steps, calls and loop heads (fast)
- Why this part: every struct copy, call and loop head must know which padding bytes are still written
- Fast: a call looks up its contract by name; a claim is found by the struct's base; a loop body is walked once at its head. Tests: `asking_whether_a_loop_loses_padding_is_linear_in_its_body` (16, 64, 256 calls; 8, 64, 512 functions), `opening_the_padding_a_loop_assigns_is_linear_in_the_assignments` (8, 32, 128 assignments; 8, 64, 512 other structs), `joining_the_arms_of_a_pass_is_linear_in_the_branches` (4, 8, 16, 64), `sharing_the_padding_loop_exits_leave_unwritten_is_linear_in_what_differs` (8, 32, 128 lent; 8, 64, 512 others)
- Slow: no new search
- Fact-stable: no lowered term changes; a read of a byte that may be unwritten is refused
- Failure: `read of uninitialized storage`
```

**Checked.** Merged with an earlier `master`: the gate passes (11,686 unit tests, all mdtests). It ran past its ten-minute budget, with other work on the machine. Clippy and `rustfmt` pass on this head. On earlier bases, with the same change:

- The raise-lower and fact-stability audits have no new failure; 686 `design/` and `examples/` files give the same result as `master`, checked together with two other pending changes.
- Generated padding programs: no wrong one accepted, where `master` accepted 208 of the first 363 and 34 of a later set.
- 305 correct programs from earlier work on written bytes: none lost. 13,805 random programs on other subjects: no verdict differs.
- Work over 170 examples: 0.30% more, at most 5.7% (`allocated-linked-list`). Four json-c integrations pass.
- Scaling tests of the nightly profile: 584 of 585. `mixed_width_owned_entry_work_is_independent_of_segment_length` fails, as on `master`.
- A second author's 2,127 programs, on this change against an earlier `master`: of 1,449 wrong ones `master` accepts 128 and this change 7. All 7 read padding after `*a = *b`, with a value that stays unknown; `master` refuses 2 of them, where the assignment stands before a `break`.

**Not run.** The rest of the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
