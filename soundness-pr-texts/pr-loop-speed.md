Title: Ask only the owners a loop's writes touch when keeping cells at its head

Design check
- Part: memory separation inside a resource composition, and loop entry (fast)
- Why this part: every proof with a loop asks these questions when the loop head is prepared, once per cell the loop might keep.
- Fast: `owned_memory_by_block` and `shared_owned_memory_blocks`, keyed by each operand's block, then `owned_memory_by_root`, keyed by each operand's written root. Scaling tests: `a_range_missing_a_cell_reads_only_the_members_at_their_roots` (kernel) and `a_loop_beside_unrelated_resources_grows_linearly_with_them` (4, 16, 32 and 64 unrelated cells or lists).
- Slow: not applicable.
- Fact-stable: lowering is unchanged and no new fact is read.
- Failure: messages are unchanged. When the new lookup does not answer, the existing candidate search still decides.

## What changes

A loop's head keeps each cell that the loop's writes miss. Deciding that asked each composition about its other owned members, so a loop beside many unrelated resources cost much more than the loop itself.

- `proves_owned_range_separate_from_pointer_with` now refuses at once when the composition cannot hold both operands in distinct members. It then asks the members filed under the two written roots before falling back to the existing candidates.
- `prepare_loop_top_state` attached the selected views twice with the same inputs, once for the guard and once for the exit. It now does so once and uses the result for both.

Neither change is meant to alter which proofs are accepted.

## Cost

Deterministic work units for the loop step beside 2 / 8 / 32 / 128 unrelated resources:

| Beside | Before | After |
|---|---|---|
| ints | 16,486 / 19,879 / 46,400 / 359,842 | 15,783 / 18,138 / 27,547 / 65,181 |
| plain lists | 17,142 / 21,384 / 38,352 / 106,224 | 16,139 / 19,379 / 32,339 / 84,179 |
| arrays | 17,051 / 23,075 / 71,651 / 657,635 | 16,312 / 21,484 / 58,012 / 457,564 |

A call beside 128 arrays was refused at the 750,000-unit step limit and now takes 524,252. Loops and calls beside arrays still grow faster than linearly, and giving away an array beside 128 others is still refused at the limit. One measured case costs more: giving away a cell, by 4 units.

## Tests

On ef311e34be, which includes master d072f3b1b0:

- `scripts/check.sh` passes.
- Clippy fails on one `let_and_return` in `src/kernel/tests/resource_tests.rs`, which master has too and this change does not touch. With that lint allowed, the workspace passes.

On 6e7ea25faa, the same change on master 48d9f78f1d, and not rerun since:

- All mdtests, including nightly ones, and the example projects pass with a temporary comparison of the old and new behavior, which reported no difference. The comparison is not part of this change.
- Nightly scaling tests: 11 kernel and 2 verifier tests fail. The same 13 fail on master 48d9f78f1d.
- The cost table above was measured there.

The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
