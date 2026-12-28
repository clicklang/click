# Fix a crash when a call is lent an abstract resource

Click crashed when a function held a resource with a computed bound, such as `owns q[k..k + 1]`, and lent an abstract resource to a call: `a state at no state has no memory or point`.

The call opens the caller's other resources to see which memory they hold. A body that reads no memory is opened without a memory state. Since #8122, computing `k + 1` asks whether the heap may have reused a block, and that state has no heap to ask. `ExecutionState::heap_may_have_reused_a_block` now answers no for such a state, and both callers use it.

The new mdtest crashed before the change and verifies now.

```text
Design check
- Part: evaluation (fast)
- Why this part: it corrects an existing check that every binary operation runs
- Fast: reads one optional field, then the existing constant-time heap check; no scan added, so no new scaling test
- Slow: nothing
- Fact-stable: reads no facts
- Failure: unchanged
```

Of 6,380 stored attack programs, only the one that crashed changes, and it is refused. `scripts/check.sh` and Clippy with warnings denied passed before the latest merge with master. The nightly suite and the fact-stability audit were not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
