Title: Refuse arithmetic on a type parameter's value without asserting

For `T: Copy` with no numeric bound, a contract such as `ensures to_integer(old(*p)) == 0` crashed `click verify` with an assertion instead of refusing the claim. Two lookups missed the type parameter: a read under `old(...)` or `at(...)` lost its declared type, and one interface check ran without the generic type context.

The claim now gets the ordinary refusal. No accepted proof changes.

**Tests**
- `charon_arithmetic_on_an_unbounded_type_parameter_is_refused` crashes without the change and passes with it.
- `scripts/check.sh --no-fail-fast` passed (11,008 tests).
- Raise-lower and fact-stability audits over `mdtests/`, run with both this change and the loop-invariant change applied: no new failures.

**Not run:** the C++ suites (they need LLVM 19.1.7, this machine has 19.1.1) and the full nightly suite. Clippy reports five findings, all in code already on master.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
