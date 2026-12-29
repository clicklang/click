# Report wrong contracts as contract errors, not internal errors

Click refused some wrong contracts with `internal error`, which tells the reader that Click itself is broken. Each now has the label that says what to change. Only labels and messages change: no program is newly accepted or refused.

- **One resource in two clauses.** Two equal `owns mutex_use(m);` clauses are now a contract error, as two clauses that own the same memory already are.
- **One mutex, different contents.** `mutex_use(&c->mu, value(c))` beside `mutex_use(&c->mu)`, in either order, or beside `mutex_use(&c->mu, limit(c))`. Click found out late and blamed a missing input borrow. It now compares the clauses by their mutex and names the second one. Only a contract's own clauses are compared, because a thread may rightly hold several shares of one mutex.
- **A resource field as a resource argument**, such as `owns leaf(next);` where `next` is a `field`. This is now a type error.
- **An `extern` contract for a function the `verifying` source defines.** This is now a type error, as it already was for imported contracts.

A duplicate caused by a call is still an error in that proof step.

Design check
- Part: admission of a contract's entry clauses (fast)
- Why this part: it checks the written clauses once, when the contract is set up
- Fast: one ordered-set lookup per clause, keyed by the mutex address; nothing held elsewhere is read. No new scaling test
- Fact-stable: no lowering changes
- Failure: ``duplicate resource fact `owns mutex_use(&c->mu, contents(c))` ``

## Tests

Six mdtests, one for each case. An mdtest checks the message and not the kind of error, so `verification_preserves_diagnoses_through_loop_and_contract_wrappers` checks the kind for all six, and for a duplicate caused by a call.

`scripts/check.sh` (11,489 tests and the fixtures), Clippy and the docs check pass. On a four-core machine the gate went over ten minutes. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
