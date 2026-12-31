# Prove the bounds of a narrowed operation again

Since #8319, `close()` refuses goals such as

```click
theorem uint8_sum(x: uint8) {
    requires x < 4;
    ensures (x as int32 + 1) as uint8 <= 4 by close();
}
```

and with them loops whose counter is a `uint8`, `int8`, `uint16` or `int16`. The nightly `mdtests/a_uint8_loop_counter_ranks_as_a_promoted_int32.md` fails for this reason.

**Cause.** The search proves an identity for each operation it needs, here `to_integer((x + 1) as uint8 as int32) == to_integer(x + 1)`. It then looked for each planned identity among the facts that its `have` steps added. An identity of two `int32` values is added as their `int32` comparison, not as an Integer one, so it was not found, taken for one that could not be proved, and dropped.

**Fix.** `prove_operation_identities` returns the identities that it left out (products whose bounds missed). The caller plans again without those only, and no longer infers them from the form of the added facts.

```text
Design check
- Part: arithmetic search behind `close()` (slow)
- Why this part: the search dropped a fact that it had just proved; checking is not touched
- Fast: no change
- Slow: the same budgets. Expansion writes the same `have` steps as before #8319, and they are the explicit syntax
- Fact-stable: lowering is not touched
- Failure: unchanged; `close()` still says which goal it could not establish
```

**Tests.**

- `mdtests/a_narrowed_operation_is_bounded_by_its_operands.md`: a sum, a difference and a product, an upper and a lower bound, and a C function that returns a narrowed sum. Fails on `master`.
- `mdtests/a_narrowed_operation_does_not_get_a_bound_it_can_pass.md`: without a bound on `x`, the narrowed sum may wrap, and the claim stays refused.
- 104 small programs that are not in the repository: theorems and loops with narrow and 32-bit values, each in a correct and a wrong version (a bound off by one, or a wrap).

  | Build | Correct accepted | Wrong accepted |
  |---|---|---|
  | before #8319 | 48 of 52 | 0 of 52 |
  | with #8319 | 16 of 52 | 0 of 52 |
  | this change | 48 of 52 | 0 of 52 |

  The four correct ones that are still refused convert `x + 1` to `uint32`, and were refused before #8319 too.

**Checked.** On an earlier `master` the fast gate passes (11,688 tests, with #8319's tests and the search boundary tests), as does the nightly mdtest above. `click audit` on it and on the first new test finds nothing. Clippy and `rustfmt` pass on this head.
 688 `design/` and `examples/` files give the same result as an earlier `master`.
**Not run.** The audits over all mdtests, and the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
