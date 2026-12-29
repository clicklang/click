# Refuse a replaced block when the new one is in a resource with cases

After a call gives up a block and returns another, Click refuses the old pointer unless something the caller holds could own the old block. A resource defined by a `match` counted as able to own any block. So after `r = trade(p)` with `ensures result != p`, a use of `p` was accepted although the block may have been freed.

A resource that holds no other resource owns only the allocations its cases name. Click now reads those, in every case the facts leave open, and compares them with the block given up. A resource that holds another one, such as a list, still counts as able to own any block; that gap stays documented.

```text
Design check
- Part: applying a verified call's contract, and leaving a loop (fast)
- Why this part: every later use of the old pointer depends on what the call or loop gave up
- Fast: reads the clauses of each returned resource's definition, once each, found by name. Scaling test a_call_that_returns_boxes_reads_each_case_of_each_once: 2 and 8 boxes, cases, and blocks given and returned together
- Slow: not touched
- Fact-stable: no lowered term changes; facts only rule out cases and tell blocks apart
- Failure: "use of a pointer into a freed allocation", as for any freed block
```

Tests: three mdtests, the scaling test, the full gate and Clippy, a sweep of the `design/` files, and the fact-stability audit [over all mdtests and examples: fill in when done]. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
