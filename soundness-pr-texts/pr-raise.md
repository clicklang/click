# Write a narrowed difference and a signed index as the terms they came from

Two forms that the raiser wrote back as another term. The raise-lower audit reports them.

1. `(n - 1u64) as uint32` was written as `n as uint32 - 1`, which subtracts at another width. It is now written as one narrowing. Two lines in `a_narrowed_difference_is_raised_at_its_own_sign.md`.
2. `p + (k as int64)` for a `uint64` `k` was written as `p + k`, another address. An index whose reading differs from its name's declared type now keeps the cast. One line in `a_signed_index_conversion_shows_in_an_element_address.md`.

```text
Design check
- Part: raising a term to Surface (slow part: what expansion and reports write). No new reasoning or search
- Why this part: the kernel terms are right; their written form was another term
- Fast: no new index. The form is chosen from the term's own type and format, and from the declared type of the name
- Slow: no budget change. The forms written are existing syntax: `(n - 1u64) as uint32`, `p + (k as int64)`
- Fact-stable: no lowering change; the audit reports 0 failing before and after
- Failure: no new refusal
```

**Test.** `a_narrowed_difference_and_a_signed_index_round_trip`. For the index it uses its own small example, because the fixture above no longer records any fact once the goal is written correctly.

**Checked.**

- `scripts/check.sh` passes on this commit (11,709 + 5 tests); Clippy and `rustfmt` pass.
- Audits over all mdtests, with an earlier version of the test: raise-lower goes from 22 to 19 failing lines, none new. Expansion has 4 claim failures in 24,385 sites, and all 4 also fail without this change.
- 688 `design/` and `examples/` files give the same result as an earlier `master`.

**Not run.** The raise-lower audit of `design/` and `examples/`, and the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
