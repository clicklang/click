# Select the arm when a rewrite turns a guard into an algebraic equality

A specification function of type `Bool` can be defined by an equality of algebraic values, such as `tag(p) == type(int32)`. Since 2f176155e1 its value keeps that equality instead of becoming `true` or `false`. When a proof rewrote the guard of `if m(v) { a } else { b }` by the function's definition, the equality stayed as the guard and no arm was selected, although lowering the same text selects one. `close()` then stopped on a guard that is already decided.

`mdtests/snprintf_character_and_percent.md` and `mdtests/snprintf_length_modifiers.md` stopped verifying for this reason. They run in the nightly suite, so the gate did not see it.

## Change

The rewrite already asked `logical_spec_if_arm`, the function lowering uses, when the replacement was itself an `if`. It now asks it for an algebraic equality as well. What 2f176155e1 preserves is unchanged, and so is its test.

## Design check

- Part: checking a rewrite step (fast)
- Why this part: the term a rewrite produces must be the one its text lowers to
- Fast: reads only the replaced guard; no index, no facts, no scan
- Slow: no new search
- Fact-stable: reads no facts; no lowering change
- Failure: an undecided equality stays the guard, as before

## Checks

`scripts/check.sh` (11,642 + 5 passed) and Clippy on ba329dbf56. All ten `snprintf_*` mdtests give their expected results. New test, which fails without the change: `a_rewritten_call_to_an_equality_selects_the_arm_it_guards`. Fact stability: 0 failing of 939,639. Raise-lower: 0 failing of 205,010 (9 before). The `design/` proofs give the same results as before. The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
