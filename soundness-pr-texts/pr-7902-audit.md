Title: Leave a read as written when the facts select a cell it cannot take

Design check
- Part: evaluation of memory loads (fast)
- Why this part: it is where the read is lowered; the change removes an outcome and adds no reasoning
- Fast: no new reads and no new scan; one flag already computed is tested
- Slow: none
- Fact-stable: the fact that selects the cell no longer changes the outcome of the read
- Failure: a read of bytes not known to be written is still refused as a read of uninitialized storage

When an equality leads a read to a cached cell of a type the read cannot take, such as an 8-byte read and a 1-byte cell, lowering ended in a type error. Without the equality the same read stays symbolic. So a fact changed the lowered result, and the nightly fact-stability audit failed on `mdtests/unfolding_a_struct_does_not_write_bytes_inside_an_eight_byte_field.md`, added in #7902.

The read now keeps the term it has without the fact. Whether its bytes were written is checked as before. A cell at the read's own address still gives the type error.

**Verdicts.** I know of no program whose verdict changes: none did in the test suite or in 36 programs written around this read.

**Regression test.** The nightly fact-stability audit, which failed on the mdtest above; there is no separate new test.

**Not changed.** An 8-byte read of bytes that were partly written through a narrower store is still refused, even where the program is correct.

**Ran.** `scripts/check.sh` passed (11,039 + 5 tests; the Rust import suite was skipped). The fact-stability audit over 452 mdtests, before merging current master: 1 failing before, 0 after. Clippy reports only the four errors in `tests/rust_import/generic_layouts.rs` that master has. The rest of the nightly suite was not run.
🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
