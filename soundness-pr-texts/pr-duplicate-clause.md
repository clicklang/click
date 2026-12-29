# Report a contract that owns one resource twice as a contract error

A contract with `owns mutex_use(m)` written twice names one permission in two clauses, which Click does not allow. Click refused it, but as an internal error, which tells the reader that Click itself is broken.

It is now a contract error, as two clauses that own the same memory already are. The same holds for `mutex_use(&c->mu, contents(c))` followed by `mutex_use(&c->mu)`, which is refused by a different check. Only the kind of error changes: no program is newly accepted or refused, and a duplicate caused by a call is still an error in that proof step.

Not covered: with the plain clause written first, or with two clauses that name different contents, Click still reports an internal error. It does not yet recognise that those clauses name the same mutex.

## Tests

One mdtest for each form. An mdtest checks the message and not the kind of error, so `verification_preserves_diagnoses_through_loop_and_contract_wrappers` checks the kind for both, and for a duplicate caused by a call.

The full local gate, Clippy and the docs check pass. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
