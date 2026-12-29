# Keep a pointer usable after a call takes a resource that owns nothing

Click refuses this correct program since #8160:

```
resource box(x: int32*, k: int32) { if k != 0 { owns allocation(x, 4); owns x[0..1]; } }
extern void drop(int32* x, int32 k) { consumes box(x, k); }

int f(int *x, int k) { drop(x, k); return x == 0; }   // requires k == 0
```

With `k == 0`, `box(x, k)` owns nothing, so `drop` had nothing to free. Click still recorded the block at `x` as possibly freed. It now skips a resource body whose condition is already known to be false, for calls and for loops. When the condition isn't known, `x` stays refused as before.

Still refused, though correct: the condition is learned only after the call, or is an `and` of which only one part is known to be false.

Design check
- Part: call and loop transfer of resources (fast)
- Why this part: the record is made there on every call and loop exit that gives up such a resource
- Fast: one lookup of the body's own condition per resource definition read; no scan of facts. No new scaling test
- Fact-stable: changes no term; it decides whether "possibly freed" is recorded
- Failure: an undecided condition keeps the existing "use of a pointer into a freed allocation" refusal

Tests: three new mdtests. `scripts/check.sh`, Clippy, the scaling tests and `scripts/audit.sh fact-stability` pass. The nightly suite was not run.


🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
