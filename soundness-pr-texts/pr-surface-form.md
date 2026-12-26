Title: Name the point a refused call reached in its pending goal

Design check
- Part: diagnostics of a refused call (neither searches nor proves anything)
- Why this part: the goal and the refusal are unchanged; only the state needed to spell the goal is kept
- Fast: no new read on an accepted call. A refused call clones its state once and walks its own pending obligations
- Slow: not touched
- Fact-stable: no lowering changes
- Failure: "pending goal: ..." instead of "pending goal has no Surface form: ..."

When a call is refused at its return, the pending goal can read a cell at the call's effect point, for example the new `*n` in a returned `owns d[0..*n]`. That point is named only when the step is accepted, and the refusal discarded the state, so the goal could not be printed. The obligation now keeps the state the call reached, and the message names it as an accepted step does: `at(statement(0).effect, n[0])`.

Limits: the goal cannot be written as a `have` before the call, because the point does not exist yet; the callee's contract has to supply it. Which calls are refused does not change.

Size: verifier +51/−5, tests +128.

Checks (on master e3e13af0e): gate passes (11,238 + 5), 350 expansion tests pass, both audits have the same entries as master 1a66d52592, and verdicts on 618 `.click` files are the same (385 accepted). Clippy reports only master's own `useless_conversion` at `src/surface/proof/driver/claims.rs:4001`. New tests: two mdtests (a plain call; an assigned call under `branch`), and one test that states the printed goal after the accepted call. Not run: nightly, cJSON, the merge with today's master.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
