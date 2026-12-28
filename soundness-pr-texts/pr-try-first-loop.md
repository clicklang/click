# Let proofs reach every loop, `if` and repeated statement around a `try`

Correct C++ proofs were refused in three places around `try`:

- **A loop or `if` first in the `try` body.** `loop`, `branch`, `step()` or `step_until` stopped at the `try`, as in `try { while (i < 2) { i = i + 1; } } catch (int e) { }`.
- **A loop or `if` right after a `try`, or first in its handler.** This was refused with "no source statement remaining" or "loop entry has no source loop".
- **A statement written the same in the `try` body and right after the `try`, or after it and first in the handler.** This was refused with "no source statement remaining", as in:

```cpp
try { h(c); y = y + 1; } catch (int e) { y = 5; }
y = y + 1;
```

No statement runs when a path enters or leaves a `try`, so the tactics now make that move first. The proof trace used to decide where a path was by comparing statements as written. It now records whether an exception reached the `try`: if one did, the handler runs next, and otherwise the statement after the `try` does.

This changes trusted kernel code in `src/kernel/proof/execution.rs`. It adds one operation that enters a `try` and one that leaves it, and removes the rule that closed a `try` when a statement looked like the one after it.

`step()` at a `try` that starts with an `if` still runs the whole `if`, as before, because existing proofs count on that.

Not fixed here: a loop in a `try` inside another loop.

Design check
- Part: statement steps and region selection, checked execution (fast)
- Why this part: it finds which statement the frontier stands at
- Fast: one source-layout lookup per directly nested `try` when entering, and one saved frame per nested `try` when leaving. No facts, states or resources are read. No scaling test: the work is the depth of nested `try`s in the source
- Fact-stable: no facts are read and no term is built
- Failure: the existing refusals, such as "`loop` requires the execution frontier to be at a loop"

Tests: 11 regressions, four of them false claims that must fail because the handler or the repeated statement runs. `scripts/check.sh` and Clippy on all targets pass. `scripts/audit.sh fact-stability` over `mdtests` gives the same records before and after: no new `differs`, and the `refused` and `paths` entries are unchanged. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
