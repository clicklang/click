# Write expansions that name the value a definition or tactic received

Three `click expand` failures on claims that verify.

1. `pure_induction_mutual_conjunction.md`: the expansion did not verify. `close()` opened a function at `n - 1` and recorded its guard as `n - 1 <= 0`. A comparison reads that arithmetic as an Integer, but the fact compares the machine value. An argument that does arithmetic now keeps its conversion, `(n - 1) as int32 <= 0`. The wrong spelling is older; since #8314 the search takes the route that writes it.
2. `user_tactic_infers_inputs.md`: the expansion did not verify. `touch()` leaves out its one held input. A requirement proved in its `by` block kept the tactic's own name for that input. It now uses the name of the instance Click selected. `step(f, { ... })` uses it too when a map leaves out an input that has a name.
3. `--claim` on `int32_le_antisymmetric` (five fixtures) gave an internal error, "has no surface certificate". The theorem is an axiom, so there is no proof to expand. The message says that, and its kind is now "unsupported".

```text
Design check
- Part: spelling of recorded facts and of call requirements (slow part: what expansion writes). No new reasoning or search
- Why this part: the kernel facts were right; the recorded Surface text did not lower back to them
- Fast: no new index. The inferred names come from the selected call's own input list, one lookup each
- Slow: no budget change. Expansion writes `(n - 1) as int32`, and `touch() by { ... }` verifies as written; both are existing syntax
- Fact-stable: reads no facts. The audit reports 0 failing on the affected fixtures
- Failure: an axiom's clause says it is an axiom with nothing to expand
```

**Tests.** `expansion_opens_a_definition_at_a_machine_difference`, `expanding_an_axiom_says_that_it_has_no_proof`, `mdtests/user_tactic_by_block_names_an_inferred_input.md`.

**Checked.**

- `scripts/check.sh` passes (11,706 + 5 tests; it ran past the ten-minute budget), and Clippy and `rustfmt` pass. The claims named above expand.
- `click audit expansion` on the 1,454 mdtests that define a function or tactic or use a step map, against `master` without the fix, on the commit before #8327 was merged in: three went from fail to pass (the first two above and the new fixture) and none got worse. `stdlib_every_symbol.md` hit a 120 s limit on both builds, so it was not compared.
- 688 `design/` and `examples/` files give the same result as an earlier `master`.

**Not fixed.** Two claims of `cpp_a_byte_of_a_generic_value_is_named_by_its_offset.md` still have an expansion that does not parse: it casts to a pointer to a template's type parameter, `this as (T **)`, which has no Surface syntax yet.

**Not run.** The nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
