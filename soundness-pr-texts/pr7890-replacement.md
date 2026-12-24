This contains all of #7890 unchanged, a merge of `master`, and one more commit. It replaces #7890, whose branch is in a fork we can't push to, and #7891, which overlaps it.

Design check
- Part — Proof expansion and Surface synthesis (slow)
- Why this part — The original proofs verify. Their generated steps need to name the same machine operations and member bounds when parsed again.
- Fast — No new checker work. Expansion looks up a returned object by address, its result by region and its layout by tag, then seeks directly to the member offset.
- Slow — Under the existing expansion and synthesis budgets, print a typed argument, a direct signed low-word observation, or a local binding for a returned record followed by its array field. Each uses existing explicit syntax.
- Fact stability — Lowering is unchanged. The spellings use the call signature, observed format and declared layout.
- Failure — Existing unspellable terms and unmatched obligations retain their diagnostics.

## From #7890

Four expansion failures in [the December 24 nightly](https://github.com/clicklang/click/actions/runs/51597555142):

- In `a_call_reads_a_written_range_at_an_offset`, the precondition for `prefix` printed `n - i` in a comparison where it was reread as exact integer arithmetic. The machine type is now preserved, as for tactic arguments.
- In `a_signed_sum_over_a_narrowed_long_is_stated`, both `scaled` and `nested` replayed a signed observation through an extra unsigned cast. The existing signed low-word spelling is used directly.
- In `a_pointer_into_a_returned_struct_reads_its_values`, the pointer passed to `same` has the bounds of the array member. Casting the record address lost those bounds, so the emitted rewrite did not cite the exact equality. The returned record is bound and the member selected.

## Added here

#7890 also added a cast to arguments whose comparison already prints with its machine type, which changed the printed proof in one mdtest and failed its CI. The cast is now added only where the printer shows no type. The commit adds 74 lines, 63 of them tests: two gate tests taken from #7891.

A member of a struct nested inside a returned struct (`….result.inner.right`) still doesn't print in a form that reads back. That is left for later.

## Checks

- Full local gate on this head: passes (11,007 Rust tests plus the mdtests and examples), including the mdtest that fails in #7890's CI, unchanged.
- Expansion audits of the three mdtests that hold the four claims: 9 of 9 sites pass.
- Eleven further arithmetic claims: all expand and read back.
- Not run on this head: Clippy, the nightly suite, the full expansion audit.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
