# Remember that a local may hold a new block after a loop or a join

After a loop or an `if`, Click knows a local that was assigned there only as some pointer. It forgot that the pointer may be to a block just allocated, so it accepted comparing it with a pointer that may have been kept from a freed one. Click could prove a result that an optimizing compiler gets wrong.

- **Loops.** If the body can pick up a new block's pointer, every pointer local it assigns is now treated as possibly that block. A body can pick one up from a local that holds it, from memory that may hide one, by copying an object, by casting an integer to a pointer, or from a call that is given one or could find one in memory. A local that held a new block before the loop may still hold it afterwards.
- **Loops that store.** The same rule now decides whether a loop may have put a new block in memory. It counts globals and address-taken locals, which were missed, and no longer counts loops that only store other pointers.
- **Joins.** A local is treated the same way when an arm of a branch leaves a new block in it, or when one of the ways out of a loop does.

Correct programs newly refused, when the older pointer is not known to be live or null:
- A loop where one local takes the new block and another an older pointer, as in `w = m; z = r;`, with `z == r` afterwards.
- A loop that makes a local's pointer from an integer, even an older pointer's, as in `l = (uintptr_t)r; z = (int *)l;`, while a new block exists.
- A loop that puts the new block in a global, followed by comparing a pointer read from memory afterwards.
- Two locals that may each be the new block or an older one, compared with each other.

Any one of these fixes the first three:
1. Say in the contract that the older pointer's object is still there, as `views r[0..1]` does.
2. Say in the loop which pointer the local holds, as `invariant z == r` does (first two forms).
3. Read the pointer before the loop (third form).

The look back over earlier stores now passes the step that records these marks. That step changes no byte; a call that writes has a step of its own.

Known gaps, listed in `undefined-behavior.md`: a pointer kept only as an integer across a loop, a call or a join.

```text
Design check
- Part: symbolic execution (fast)
- Why this part: a loop's head and a join decide what the state after them records
- Fast: a fixed number of walks of the loop body while its head is built, and none when no new block exists; a join looks at each arm's value of the locals it joins. Test: `asking_whether_a_loop_moves_a_new_block_is_linear_in_the_body` (16, 64, 256)
- Slow: nothing
- Fact-stable: no facts are read when marking; the marks only refuse comparisons
- Failure: the existing refusal, unchanged
```

Measured against the previous commit and master e4eaa9afcd:
- 9,882 mdtests, examples and design files: only this change's own tests changed verdict.
- 3,000 random programs with loops and joins: of 443 that should be refused, 11 were accepted before and none is now. Of 2,554 correct ones, 9 are newly refused and 910 are newly accepted, because a loop that only stores older pointers no longer counts. Three more, which the generator mislabelled as wrong, are accepted before and after.
- 1,260 programs aimed at loops that carry a new block: of 234 that should be refused, master accepts 123 and this accepts none. Of 1,026 correct ones, 96 are newly refused and 17 newly accepted; 85 of the 96 are the first form above.

Before the latest merge with master: `scripts/check.sh` (11,338 tests), Clippy and formatting. Merged with master a430638ab4, `click audit fact-stability` had 0 failures in 1,013,853 checks. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
