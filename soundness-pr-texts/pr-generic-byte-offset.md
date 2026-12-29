# Name a byte inside a value of unknown size by its byte offset

Design check
- Part: raising, used by expansion and the raise-lower audit (slow)
- Why this part: the kernel's address is right; only its Surface text was wrong
- Fast: no change
- Slow: no new search; one type test per pointer raised; expansion writes `byte_offset(p, n)`, which already exists
- Fact-stable: lowering is unchanged; the audit reports 0 failing
- Failure: a position with no constant offset stays unraised, as before

**Cause.** In a C++ template body, a `T` has no known size, and Surface refuses to step a pointer to one. Raising counted it as the eight bytes its cell models, so byte 8 of `v` was written `&v + 1`, which doesn't lower. This broke the raise-lower principle for facts and goals about bytes past the first eight.

**Fix.** Such a byte is now `byte_offset(&v, 8)`, whether the value is named by a reference, a pointer local or a pointer loaded from memory. No contract, C++ source or existing fixture changes.

**Tests.** New mdtest `cpp_a_byte_of_a_generic_value_is_named_by_its_offset`, with its checked-in import, and unit test `a_byte_of_a_generic_value_raises_as_its_offset`, which covers the reference and the stored pointer. No test covers a pointer local on its own. The mdtest already verified before the fix; the facts it states did not round-trip.

**Checks.**
- `scripts/check.sh`: exit 0 (11,489 + 5 passed, 986 skipped)
- `cargo clippy --all-targets -- -D warnings`: exit 0
- The new unit test isn't in the fast gate; run by name, it passes
- Raise-lower audit over examples and mdtests: 33 failing before, 31 after. The two fixed are `cpp_a_call_writes_past_the_first_bytes_of_a_generic_value` and `cpp_a_generic_store_replaces_a_known_byte_past_its_first_bytes`; no new failures
- Fact-stability audit: 0 failing of 1,024,014

**Not run.** The nightly suite, the live C++ and Rust suites, and the expansion audit.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
