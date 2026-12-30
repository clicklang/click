# Follow a kept copy of a freed pointer through a contract

A pointer copied by `memcpy` and then kept by a call was accepted after its block was freed:

```c
memcpy(&a[1], &m, 8);
keep(a);              /* consumes uninitialized(a[1..2]); produces a[1..2]; ensures a[1] == old(a[1]); */
free(m);
return a[1] == 0;
```

The search for copies followed the writes to a cell, but not a promise that the cell is unchanged. When the proof applies `bytes::decode_pointer` to the copy, an equality with `m` exists and the use was already refused. This proof just leaves that step out. The same held with `realloc`.

The search now also goes on from a pointer that a fact states to be the same as the one read. These count towards the existing limit of eight.

A pointer carried through more than eight such promises or copies counts as freed after any free, unless something shows it live or null. This also refuses correct programs in which a pointer to another block goes through more than eight such calls and copies in a row and is then used after an unrelated free.

Design check
- Part: checking of pointer uses (fast)
- Why this part: every use of a pointer value already asks this question
- Fast: the pointer's stated equals come from the equality index, keyed by the pointer; more than eight equals end the search, and at most eight pointers are followed. Scaling test: `a_read_with_too_many_stated_equals_counts_as_freed` (1, 8, 9, 16, 64, 256 equalities, as a chain and as a star)
- Slow: not touched
- Fact-stable: facts only refuse the use; no term changes
- Failure: `use of a pointer into a freed allocation`, or `use of a pointer into a block that realloc may have freed`

Not covered: a contract that keeps the copy only as a number (`ensures a[1] as uint64 == old(a[1]) as uint64`) or under an implication. The first is documented here; the second already was.

Tests, on this change together with three other small ones (each PR's own CI runs it alone):
- `scripts/check.sh`: 11,657 tests and 5 more pass; Clippy and `rustfmt` pass on this head.
- About 5,370 mdtests, examples and design files compared with master a8944eca49: no existing file lost.
- Raise-lower and fact-stability audits: no new entry.
- Not run: the full nightly suite. Of 695 nightly tests picked, 693 passed; the other two, `mixed_width_owned_entry_work_is_independent_of_segment_length` and `expanded_roundtrip_marginal_and_per_source_byte_work_are_logarithmic`, fail on master too.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
