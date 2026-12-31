# Refuse a byte step whose bound the facts settle, without a panic

`(unsigned char *)(void *)(a + 1) - (unsigned long)n` with `requires n < 0` made `click verify` panic with "an undecided guard's negation should be consistent".

The step owes two bounds, `0 <= n` and `n <= 2`. The query for `n <= 2` left it open, but adding its negation as a path fact finds more: `n < 0` refutes it. So the bound holds and there is no path on which it fails; it now owes nothing. The other bound, `0 <= n`, is still owed, and it refuses the program. A step that leaves the array is not accepted.

```text
Design check
- Part: pointer formation guards in evaluation (fast)
- Why this part: the panic is in the guard check itself, in `owed_guard_paths`
- Fast: no new read or search; the result `add_arithmetic_branch_fact` already returned is used instead of unwrapped. The work per guard is unchanged
- Slow: no change
- Fact-stable: the facts only decide whether a bound is owed; the term is unchanged
- Failure: unchanged, "pointer arithmetic left the pointed-to object"
```

**Tests.** One mdtest with the panicking program (refused) and one with `0 <= n and n <= 2` (passes).

**Checked.**

- The fast gate passes (11,709 tests) on the previous `master`; Clippy and `rustfmt` pass on this head.
- 7,000 generated programs with one or two byte steps: the only changed verdict is one wrong program that used to panic and is now refused.
- 100 variants aimed at sibling functions: 8 panicked, all in this function, and are now refused; the other 92 verdicts are unchanged.
- 688 `design/` and `examples/` files give the same result as an earlier `master`.

**Not run.** The nightly suite and the audits.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
