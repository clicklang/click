# Give each path of a call its own literal length

Design check
- Part: call-value planner behind an expandable step (slow)
- Why this part: it fills a call's omitted `let` value, which the call map can already state.
- Fast: no change. Checked-only replay has no planner.
- Slow: the existing literal scan, budget and scaling test are unchanged; each path now records its value. Expansion writes one call map per case. Explicit syntax: the call map's value argument.
- Fact-stable: no lowering change. The audit has 0 failing lowerings before and after, with the same tracked counts (242 refused, 1 read-resolved).
- Failure: a step that ends with one path but needs two lengths is refused, naming the parameter and both values.

`len(c ? "abc" : "a")` views a string of a different length on each path. The planner kept one inferred length for the whole statement, so the second path was refused for lack of a held `cstr_at`, and the refusal named neither the lengths nor the needed split. Correct programs that call a `cstr_at` function on such an argument were refused.

Each path is now checked at its own length. The step then has two successors. The implicit tail splits the proof on their condition and plans each case again, and a written `step()` names the condition to split on.

Tests: three mdtests cover the implicit tail, a written `step()`, and a false claim that lends one arm's length to the other; an expansion test and a unit test cover the call maps and the conflict. No program is known that reaches the two-lengths refusal, so only the unit test exercises the conflict behind it.

Checks, on this branch merged with f77ae569a6:
- `scripts/check.sh`: exit 0, 11,479 + 5 tests, with the Rust import suite.
- `cargo clippy --all-targets -- -D warnings`: clean.
- Nightly: only the 9 tests selected by name for this change, all passed. The rest of the nightly suite was not run.
- `scripts/audit.sh fact-stability`: 0 failing of 1,021,442 checks here and of 1,021,191 on master.
- 634 generated programs against master: 5 correct ones that master refuses are now accepted, and no other verdict changes. All 62 expansions checked verify.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
