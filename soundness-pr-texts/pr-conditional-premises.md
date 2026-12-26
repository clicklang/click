Title: Read premises through a decided `if` with a converted arm

#7992 made an `if` with arms of different types convert the selected arm, as C does. Before that, `close()` dropped the conversion, which was unsound but also proved many true statements. This change proves most of those again, from the conversion:

```click
theorem c(y: int32, x: int64, k: int64) {
    requires k <= (if 1 == 1 { y } else { x });
    ensures k <= y by { close(); }
}
```

When a premise reads an `if` through a conversion and the guard is decided, `close()` states that premise again with the selected arm in place of the `if`, then goes on from there. `deduce` does the same for the premises it lists, and only listed facts can decide a guard.

It also fixes an internal error: for `(if 1 == 1 { y } else { w }) == (if g == 1 { y } else { y })`, with `y` int32 and `w` int64, the search planned a step that Click's own check refused.

**It also repairs four nightly tests that #7992 broke.** After `rewrite(x, 9u32)`, a goal such as `to_integer(k) + to_integer(if y == 8u32 { x } else { 3u32 }) <= to_integer(k) + 9` failed with "no Click spelling". `rewrite` left a plain word in the arm, and since #7992 no written literal lowers to that. It now puts in the literal that `9u32` lowers to. The same repair fixes a call argument, `same(x)`, that already failed before #7992. `~x` in that position still fails, as it did before.

**What it restores.** One-premise theorems over an `if` with a constant guard, for every pair of int32, uint32, int64 and uint64:

| Of the 272 that master proved before #7992 | Refused by master now | Refused here |
|---|---|---|
| Correct (266) | 148 | 12 |
| False (6) | 6 | 6 |

The 6 false ones say that a signed `y`, converted to unsigned, being above 5 makes `y` above 5; that fails at `y == -1`.

**Still refused though correct (12).** A signed `y` converted to uint64 inside the `if`, with `==`, `<=` or `<`, and a conclusion about `to_integer(y)`. Four (int32 with `<=` or `<`) verify with two lines:

`have (if 1 == 1 { y } else { x }) == (y as uint64) by { close(); } have to_integer(y as uint64) <= 5 by { close(); } close();`

For the other eight I found no way round unless `0 <= y` is known. The same step without any `if`, from `to_integer(y as uint64) == 5` to `to_integer(y) == 5`, was not proved before #7992 either.

```text
Design check
- Part: the search behind close() and deduce (slow); the literal rewrite puts into a goal (fast)
- Why this part: reading a premise through a decided if is reasoning, not lowering or checking
- Fast: rewrite reads only its own replacement; constant work, no lookup, no new scaling test
- Slow:
  - When: close()'s last strategy, tried only after every other one has missed; never inside itself, though one close() can try it for more than one of its sub-goals
  - Bound: at most 16 facts connected to the goal that read an if through a conversion; 4,096 steps over their terms in all; then one more solve, skipped when every restated premise still reads an undecided `if`. All of it runs under the tactic's own work budget
  - Cost, measured on a goal that fails: 9,000 units with one such premise, 11,400 with 2, 17,500 with 4, 29,800 with 8, 53,400 with 16 and 67,900 with 32, on top of about 480,000 for the whole run
  - Budget: in 19 of 6,000 random programs, all refused by master too, a failing close() ends with an exhausted budget instead of naming the goal. The restated premise is a new fact there, so the second solve is not skipped
  - Past the bound: with 17 connected premises of this form, the one that matters can be missed; the author then writes the have
  - Expansion: writes the have below, which an author can write
  - Scaling tests: a_conditional_premise_is_stated_beside_unrelated_conditionals (4, 16, 64) and a_miss_restates_a_bounded_number_of_connected_conditionals (32, 64, 128)
- Fact-stable: lowering is not touched
- Failure: the ordinary close() or deduce miss, naming the goal
```

`click expand` writes this for the theorem above:

```click
have k <= ((y as int32) as int64) by {
    have (if (1 as int32) == (1 as int32) { ((y as int32) as int64) } else { x }) == ((y as int32) as int64) by {
        close();
    }
    rewrite(((y as int32) as int64), (if (1 as int32) == (1 as int32) { ((y as int32) as int64) } else { x }));
    close();
}
close();
```

**Checks**, on b7ee756a24 with master 1a66d52592 merged in:
- `scripts/check.sh` with Charon: 11,243 tests passed, and the 5 separate fixture tests.
- The four nightly tests that fail on master, and the other eight of their family: pass.
- Clippy: one error, `useless_conversion` at `src/surface/proof/driver/claims.rs:4001`. It is already in master and this change doesn't touch that file. Because of it, Clippy did not reach the targets that build on the `click-verifier` library.
- Both audits: exit 0, with the same recorded entries as master.
- 618 checked-in `.click` files: the same result as master, 385 accepted by both.
- Not run: the rest of the nightly suite.

Independent checks, on this head:
- Random programs (6,000), against master e3e13af0e9: 0 of 2,305 false ones accepted, all 1,886 correct ones that master verifies still verify, and 453 more verify. About 9% more time in total.
- Programs aimed at the `rewrite` repair (5,000 random, 450 by hand): 0 of 2,719 false ones accepted, 114 more correct ones verify, none lost. The internal errors master gives on some of them are gone.
- cJSON, on this head against master 1a66d52592: 33 of 33 verify, with 0.13% more tactic work. The largest rises in one step are 30,384 units (to 177,156) and 29,693 (to 415,149), both far below the limit.

Size against master: +296/-9 in the verifier, +10/-1 in the search lists, +11 in a design note, +356 in tests. No existing test or expected output changes.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
