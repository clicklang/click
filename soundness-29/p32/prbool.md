Title: Compute a converted Boolean and skip a rewrite by its bare guard

`_Bool g; int f(void) { return g; }` with the byte of `g` known to be 1 stopped
with an internal error when it claimed `result == 1`:

    proof search planned a step that Click's own check refused
    equality: 1 != 0
    goal: (1 != 0) as int32 == 1

Nothing false was accepted; correct proofs were blocked. The smallest case has
no C in it: `((if 1u8 == 0u8 { false } else { true }) as int32) == 1`.

There were two causes:

- The search replaces a conditional by the arm its guard selects. For a Boolean
  literal arm, "conditional == true" lowers to the bare guard `1 != 0`, which is
  no equation for `rewrite`. The refusal is now an ordinary missed candidate.
- The goal check did not compute an integer converted from a Boolean whose
  guard compares literals. It now does, at every integer width, for a plain or
  negated guard.

Design check
- Part: proof construction (fast) for the computation; smart tactics (slow) for
  the candidate.
- Why this part: the goal is closed, so `close()` must compute it without search,
  as it does for a conditional with integer arms.
- Fast: reads only the goal's own operands, no index and no facts;
  `literal_boolean_cast_computation_skips_what_it_does_not_select`, sizes 16, 64
  and 256, same work at each.
- Slow: no new search or budget; expansion writes the `rewrite` and `close()`
  it already had syntax for.
- Fact-stable: lowering is unchanged.
- Failure: an ordinary unproved goal.

Tests: four mdtests (a known byte at six result types, a false value, the
computation alone, a false computation) and the scaling test. One of them keeps
a proof with Boolean variable arms, which must go on verifying.

Ran: `scripts/check.sh` (exit 0: 11,632 tests, then 5) and Clippy (clean) on
3773be9462; fact-stability (0 failing of 79,545) and raise-lower (4 failing of
18,445, the four #8271 fixes) on the mdtests about `free`, `realloc` and
allocations. The two audits and the expansion audit on 36 Boolean mdtests ran on
the older base 86c7faf888, with no failure that master did not have. Not run:
the nightly suite, the integrations.

Still an ordinary search miss, as before: `requires g == true;` does not prove
`result == 1`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
