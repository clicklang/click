Design check
- Part: simple tactics (fast)
- Why this part: `apply` already makes this check for pure theorems; execution theorems skipped it.
- Fast: no new read. The existing check looks up the applying theorem's rank by name in `proof_order` and the instance by bound and type. Its existing scaling test is in `src/scaling_tests/surface/bounds.rs`.
- Slow: unchanged.
- Fact-stable: no facts are read and no lowering changes.
- Failure: "instance `B<T>` is unavailable until its laws are proved (circular or forward justification)".

An `executes` theorem could apply a law through an instance whose proof comes later in the file, because `verify_execution_theorem` never recorded which theorem was being proved. Pure theorems already refuse that. No false claim was found that uses the gap, since a pure theorem cannot yet apply an execution theorem in a way that closes the circle; this makes the two kinds follow the same documented rule.

`bound_law_executes_forward` must fail and verified before this change. `bound_law_executes` is its valid twin. Not run: the nightly suite and the Rust import tests.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
