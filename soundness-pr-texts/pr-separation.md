# Look for a separation's enclosing range in its own object only

To prove `have separate(A, B)`, the search tries owned ranges that may enclose `A`. It tried ranges of other objects too. One of those can belong to a compiler temporary with no name in the source, and the search then stopped with "a separation restriction source has no Surface form". This broke `design/charon-trial/iterator-loans/slots.click` after #8318, until its proof line was corrected on `master`.

The search now skips a range that is known to be in a different object, since it cannot enclose any of `A`. No placeholder is used, and a range that may be in the same object and cannot be named still gives the error.

#8318 is right to refuse the `[0..8]` that `slots.click` used to state: the size of a generic `Iter` is not known, so 8 bytes may leave it. `master` already states `sizeof(...)` there. `[0..8]` is now refused with "could not establish", which says what is wrong.

```text
Design check
- Part: the search behind `have separate(...)` (slow)
- Why this part: only the search's candidate list changes; what is checked stays the same
- Fast: no change
- Slow: same budget with fewer candidates; expansion writes the same restriction from a named range as before
- Fact-stable: lowering is not touched
- Failure: "could not establish `separate(...)`"
```

**A changed test.** `a_search_that_runs_out_of_work_while_instantiating_is_unsuccessful` expects the search to run out of its budget. With fewer candidates it finished inside the budget and refused the program for another reason. The loop now takes four rounds instead of two, so the budget runs out again; the expected message is unchanged. The two-round program is still refused.

**Checked.**

- New test `rust_vec_iterator_is_separate_from_its_vec_over_its_own_size`: the iterator's whole size is accepted and `[0..8]` is refused. Without the fix it fails with the old error.
- `scripts/check.sh` passes on an earlier `master` (11,704 + 5 tests); Clippy and `rustfmt` pass on this head.
- 688 `design/` and `examples/` files give the same result as an earlier `master`.
- The raise-lower and fact-stability audits have the same failures as `master` at db01aeb078 (23 and 0).

**Not run.** The expansion audit over all mdtests, and the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
