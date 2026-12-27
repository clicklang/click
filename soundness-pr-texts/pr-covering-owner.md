# Find the range that covers a claimed part at a function's exit

```text
Design check
- Part: closing a goal by a held fact (fast)
- Why this part: the partition at the exit already answers the goal; without it the search spends its budget and fails.
- Fast: looks up the goal's two resources in the held partition, by exact resource, by base address, and by the equality index. Asked only of the goal as written, not of the goals a search rewrites it to. It follows an explicit alias only when it is the only one. Scaling tests: `a_refused_held_separation_does_not_walk_the_aliases_of_its_base`, 4 to 256 aliases, and the existing `held_separation_tests` for unrelated owners.
- Slow: unchanged. Expansion keeps `close()`, which replays this lookup without a search.
- Fact-stable: not touched
- Failure: unchanged
```

`separate(buffer(p), memory(b[1]))` holds when the function holds `buffer(p)` beside `b[0..4]`. A `have` before the exit found the covering range, but `close()` at the exit looked only for an owner of exactly `b[1]`, then ran out of budget searching. It now uses the same lookup as `have`.

The lookup also tried every alias of a pointer. It now follows one only when there is no other, and leaves the rest to the equality index.

Two mdtests cover a cell held beside a grown resource, and the cell that resource took in, which is still refused.

Full gate: 11,341 tests passed. Nightly tests were not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
