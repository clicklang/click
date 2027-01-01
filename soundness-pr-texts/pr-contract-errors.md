# Report four contract mistakes as contract or type errors

These mistakes in a sidecar were reported as internal errors, which told the author that Click had failed:

- Two clauses of one contract that name the same resource: now a contract error.
- Two `mutex_use` clauses of one contract for the same mutex, with different contents, or with contents in only one of them: now a contract error. The clauses are compared by their mutex. A proof state may still hold several shares of one mutex.
- A resource's `field` passed as an argument of a resource in its body: now a type error.
- An `extern` contract for a function that the `verifying` source defines: now a type error.

All of these were refused before, so no program is newly accepted or refused.

**Tests.** Six new mdtests, one for each mistake and each order of the mutex clauses. A table in `src/bin/click.rs` checks the category each one is reported under, and that a duplicate owed at a call site is still a tactic error.

**Checked.** The gate passes (11,775 unit, API and proof tests, plus the mdtests and examples). On 2,317 design, example and everyday files, no verdict or message differs from `master`. The fact-stability audit has no failure, and the raise-lower audit fails on the same 48 facts as `master`. Clippy reports nothing in the changed files; its two complaints, in `tests/rust_import`, are on `master` too.

**Not run.** The nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
