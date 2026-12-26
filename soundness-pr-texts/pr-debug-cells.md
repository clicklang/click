Title: Compare cells by value whether or not two states share their runs

A debug build of Click stopped with an internal assertion on a correct program: a cell written in one arm of an `if`, kept by a loop in the other arm, joined while a view is active. Release builds have no such assertion and verify it.

**Cause.** A cell records whether it was written or observed. The debug check counted two cells with one value but different records as different. The fast comparison that release builds use ignored the record when the two states' runs of cells differ, and counted it when they share them.

**Fix.** Two cells differ when their values differ, in both cases and in the debug check. No proof rule reads the record; it is only copied and compared.

**Not a soundness fix.** I found no case where a release build misses a changed value:
- 2,800 random programs (nested joins, different values per arm, stores in loops, calls, active views): 0 of 1,435 false ones accepted, before or after. The debug check, now comparing values, never fired.
- On 1,200 of them run on three builds, the old debug build crashes 12 times and the new one never. The new build and the old release build give the same verdict on all 1,200.
- A loop that rewrites a cell with the value it already holds, outside what the loop owns, is still refused at the write.

```text
Design check
- Part: comparison of two memory states (fast)
- Why this part: joins, loop exits and loads compare states through it
- Fast: visits only the cells the states do not share, as before; two keyed lookups per changed cell. run_operations_cost_the_same_whatever_the_number_of_runs now covers this case at 1, 10, 100 and 1,000 runs
- Slow: not touched
- Fact-stable: reads no facts
- Failure: none of its own
```

**Checks:**
- `scripts/check.sh` with Charon: 11,238 tests passed, and the 5 separate fixture tests.
- Both audits: the same recorded entries as master 1a66d52592.
- 618 checked-in `.click` files: the same result as that master, 385 accepted by both.
- Clippy: only the error already in master (`claims.rs:4001`), which stops it before the targets that build on the `click-verifier` library.
- Not run: the nightly suite and cJSON.

Size: +22/-4 in the verifier, +133 in tests. No existing test's expected result changes.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
