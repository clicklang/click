# Read a counted resource where its count is known positive

Since a resource held `k` times shows its memory only when `k` is known positive, some correct programs that read it under a C test need a longer proof. This restores part of that.

- A unit opened and folded again joins back into its symbolic count. With no proof written, a read under `if (k > 0)` of an ordinary resource verifies.
- `observe(k of R(p))` on an `authorized` resource shows its body where `k` is proved positive. The total still needs the authority.

```text
Design check
- Part: resource algebra and `observe` (fast); the implicit closer (slow)
- Why this part: joining units is what a consume already does for constant counts; opening a member is an explicit tactic
- Fast: one lookup by resource, then one pair sum; no scan. No new scaling test
- Slow: the closer folds one unit only when the outcome holds exactly one fewer than claimed; expansion writes
  `unfold(...); step(); fold(...);`, which verifies again
- Fact-stable: no lowering change; audit 0 failing
- Failure: `observe` on a count that may be zero is refused
```

Before the latest merge with master: `scripts/check.sh` and `scripts/audit.sh fact-stability` (0 failing). The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
