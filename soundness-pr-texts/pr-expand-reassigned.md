Design check
- Part: expansion, raising a term to Surface syntax (slow)
- Why this part: the proof already verifies; only writing it out failed
- Fast: not touched
- Slow: no search and no new budget; one lookup by program point id, then that point's oldest name. Expansion writes `at(<point>, ...)`, which authors can already write
- Fact-stable: lowering is not changed and no facts are read
- Failure: if the point has no usable recorded name, raising continues as before

`click expand` failed on a valid proof when an array argument's pointer was reassigned after the read. Assigning a pointer local creates no new program point, so one point can have several names, and at the later ones the local already holds the new pointer. Expansion used the current state or the newest name, where the original pointer can no longer be written.

It now uses the point's oldest name, where the locals still have the values the point was reached with.

The regression test `an_array_argument_expands_at_the_point_before_its_pointer_was_reassigned` covers two C variants.

Not covered: a pointer advanced before the store and then used as `p - 1`. No name of that point has the old pointer, so this needs a different written form.

Tested on ce03b85bb5: the fast gate passes except `charon_core_methods_verify_against_their_library_contracts`, which timed out under load and passes alone. All 892 nightly expansion tests pass; the rest of nightly was not run. The raise-lower and fact-stability audits report the same failures before and after.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
