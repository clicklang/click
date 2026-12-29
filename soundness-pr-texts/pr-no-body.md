# Refuse proofs of functions that have no body

Click checked two kinds of contract against an empty body, so a proof could establish whatever doing nothing establishes:

- a contract for one instance of a generic Rust type's destructor, `impl Drop for Q<u32>` or `impl Destruct for Q<u32>`, where the source has `impl<T> Drop for Q<T>`. A destructor that panics could be called with no precondition.
- a proof of a C++ pure virtual method. With no override in the source, a caller relied on the claim and no assumption was listed.

Both are now refused. State the first once, on the generic type, and the second as an `extern` contract, which is listed as an assumption.

Design check
- Part: checking a contract's target (fast)
- Why this part: every proof needs a real body before it is executed
- Fast: one lookup by function name per import; no scaling test added
- Slow: none
- Fact-stable: no facts read; fact-stability audit unchanged
- Failure: a refusal naming the function and how to state its contract

Tests: a C++ mdtest and two parser and interface tests. On master 4179d86a1b, together with a separate crash fix that is not in this PR: `scripts/check.sh` (11,482 tests) and Clippy pass, as do the 79 Rust import tests about destructors, generics and owned values, nightly ones included. The fact-stability audit has 0 failing. The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
