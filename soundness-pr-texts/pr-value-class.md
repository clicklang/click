Title: Find a resource by an equal value argument

```text
Design check
- Part: resource lookup (fast)
- Why this part: every call that needs a resource asks this question
- Fast: one read of the class index, keyed by the resource's kind, name, argument count and the equality class of its first argument; scaling test equal_value_owner_lookup_is_independent_of_other_owners_and_names at 1, 16, 64 and 256, growing both the other resources and the names equal to the value
- Slow: none
- Fact-stable: no lowering or evaluation change
- Failure: as before, "missing resource fact ..."
```

A call that needs `slot(w)` found the caller's `slot(u)`, given `w == u`, only when the caller held no other `slot`. With two, a correct program was refused.

Resources whose first argument is a pointer were already filed under that pointer's equality class. Those whose first argument is a value now are too. The existing check still compares every argument, so the index only chooses which resource to check. If two held resources are in one class, neither is chosen, as before.

- One existing fixture changes: `mdtests/c_step_contract_same_statement_calls.md` is still refused, but now with `ambiguous callback resource transition; use step(Contract) to select one`, because the owner is found.
- Tests: seven mdtests (six new, one with a changed expected message), one scaling test, and one Rust regression with a true and a false version.
- No program is known that verified before and is now refused.

Checks: `scripts/check.sh` passes (11,239 unit tests and the 5 fixture groups). The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
