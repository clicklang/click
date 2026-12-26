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
- Part: the search behind close() and deduce (slow)
- Why this part: reading a premise through a decided if is reasoning, not lowering or checking
- Fast: not touched
- Slow:
  - When: close()'s last strategy, tried only after every other one has missed; once per close(), not nested
  - Bound: at most 16 facts connected to the goal that read an if through a conversion; 4,096 steps over their terms in all; then one more solve, skipped when every restated premise still reads an undecided `if`. All of it runs under the tactic's own work budget
  - Cost, measured on a goal that fails: 9,000 units with one such premise, 11,400 with 2, 17,500 with 4, 29,800 with 8, 53,400 with 16 and 67,900 with 32, on top of about 480,000 for the whole run
  - Past the bound: with 17 connected premises of this form, the one that matters can be missed; the author then writes the have
  - Expansion: writes the have below, which an author can write
  - Scaling tests: a_conditional_premise_is_stated_beside_unrelated_conditionals (4, 16, 64) and a_miss_restates_a_bounded_number_of_connected_conditionals (32, 64, 128)
- Fact-stable: lowering is not touched
- Failure: the ordinary close() or deduce miss, naming the goal
```

`click expand` writes this for the theorem above, and it verifies:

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

**Checks**, on ed6efe5203 with master f7a2f9213 merged in:
- `scripts/check.sh` with Charon: 11,220 tests passed, and the 5 separate fixture tests.
- Both audits: the same failing entries as that master.
- 618 checked-in `.click` files: the same result as that master (385 verify; 233 fail on both when run alone).
- Clippy: 3 errors, all from master, in two test files this change does not touch.
- cJSON: 33 of 33 verify, with 0.03% more checking work.
- An independent set, compared with that master: 0 of 2,305 false claims accepted; of 3,110 correct ones, 454 more verify and none is lost. 258 expansions of gained proofs verify on both.
- 29 of those programs, with a nested `if` whose inner guard is not directly known, now run out of budget where master answered "could not prove". None verified before. Failing searches take up to about 4 times as long, at most about 2 seconds.
- Not run: the nightly suite.

Size: +277/-5 in the verifier, +10/-1 in the search-boundary lists, +11 in docs, +299 in tests.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
