# Check a loop written directly in a `with` block

A `with (r) { ... }` block whose body reaches a `loop` stopped with an internal error: "no checked proof driver accepts this proof script's shape". The same proof written with `unfold` and `fold` verified. The loop is now checked in the block as one operation, the way it is outside.

A loop that leaves by `break` after writing a cell of the open resource was refused for a second reason. Opening a resource publishes a view of each cell, and a write drops that view, so the two ways out of the loop held different resources. The exits now agree when one only has an extra view of a range that both own: the owner allows the same reads. A view with no owner, a view beside an owner of other bytes, and a borrow-bound view still count as different.

```text
Design check
- Part: loop exit comparison and statement execution (fast)
- Why this part: every loop join needs one resource context for the code after it; no search is added.
- Fast: for each supported fact that the comparison already visits, one lookup of the owner by its exact range. No new collection is visited. There is no new scaling test.
- Slow: unchanged. Expansion of a proof with a loop in a `with` block replays (new expansion test).
- Fact-stable: lowering is not touched.
- Failure: exits that differ in what they own are refused as before, and a `return` from inside the block still needs a `fold` first.
```

Tests: five mdtests (two accepted; three refused: the loop breaks the resource, one exit gives the cell away, a `return` leaves the resource open), a unit test of the exit comparison, and an expansion test. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
