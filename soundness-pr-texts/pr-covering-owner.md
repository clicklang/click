# Find the range that covers a claimed part at a function's exit

```text
Design check
- Part: closing a goal by a held fact (fast)
- Why this part: the partition at the exit already answers the goal; without it the search spends its budget and fails.
- Fast: looks up the goal's two resources in the held partition, the same lookup a `have` already does. Asked only of the goal as written, not of the goals a search rewrites it to. The existing `held_separation_tests` cover its scaling with unrelated owners. On a miss it still tries each alias of the claimed pointer, as it does for `have` today.
- Slow: unchanged. Expansion keeps `close()`, which replays this lookup without a search.
- Fact-stable: not touched
- Failure: unchanged
```

`separate(buffer(p), memory(b[1]))` holds when the function holds `buffer(p)` beside `b[0..4]`. A `have` before the exit found the covering range, but `close()` at the exit looked only for an owner of exactly `b[1]`, then ran out of budget searching. It now uses the same lookup as `have`.

Two mdtests cover a cell held beside a grown resource, and the cell that resource took in, which is still refused.

Full gate: 11,340 tests passed. Nightly tests were not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
