# Look past a write that covers part of a copied pointer

An integer read from bytes is checked for where the bytes came from: one that holds a new block's pointer may not be compared with a pointer possibly kept from a freed block. That search stopped at any store starting at the cell and at any call that was not a copy, so this comparison was accepted:

```c
memcpy(bytes, &n, 8);
memset(bytes + 7, 0, 1);
memcpy(&b, bytes, 8);
same = b == (uintptr_t)q;
```

`bytes[0] = 0` in place of the `memset` was accepted as well. A store narrower than the cell, or a call not shown to write all of it, now leaves the search going, since the other bytes are as they were. The comparison is refused with the existing message. A `memset` over all eight bytes still ends the search.

No program with a wrong value is known; the comparison is one the rule already refuses.

## Design check

- Part: undefined-behavior check of a comparison (fast)
- Why this part: it is the existing check of each comparison of such integers
- Fast: the search still looks at no more than the last 16 memory steps in all. At a call it asks, for each range the call may write, whether the range holds the cell; it already asked whether each is separate from it. Existing scaling tests `values_an_integer_read_may_give_are_looked_for_in_bounded_work` and `values_a_copied_integer_may_have_are_looked_for_in_bounded_work`
- Slow: not touched
- Fact-stable: facts only refuse or allow the comparison; no term changes
- Failure: `use together of integers made from a new allocation and from a pointer that is not shown to point to a live object`

## Tests

Two mdtests: `an_integer_partly_written_over_is_still_of_the_new_block.md` (refused) and `an_integer_written_over_whole_is_not_of_the_new_block.md` (passes).

Run on this commit, which is directly on master 6534df660e:

- `scripts/check.sh` passes (11,484 tests), and Clippy with warnings denied is clean.
- All 9,620 mdtests and examples were verified with master and with this change. The only verdict that differs is the new refused mdtest.
- 11 sets of generated and handwritten programs: 2,234 correct ones verify with master and all still do. Nothing is newly accepted, and 4 comparisons are newly refused, all of this kind.
- `scripts/audit.sh fact-stability`: records are identical to master's.

Not run: the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
