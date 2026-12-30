# Count a stated separation at every step beside a live view

`have separate(memory(a[1..2]), memory(r[0..1]))` did not cover `a[1] = 9` while a thread read `a[0]` through `r`: the step's own goal carries the array's identity where the statement carries `r`'s, though both name the same bytes. The comparison by bytes was used only for a function's written requirements. It is now used wherever a write is checked against live views.

One condition is removed in `transition_certification.rs`. Three mdtests: the write that now passes, and refusals for a separation of other bytes and for one stated before the pointer moved.

Design check
- Part: checking a step's obligations (fast)
- Why this part: the step already compares the write with each live view; this only answers it from a fact the proof stated
- Fast: no new lookup or search; the existing comparison by bytes runs for these steps too
- Slow: not touched
- Fact-stable: a stated fact only discharges the obligation; no term changes
- Failure: `missing resource fact`, as before

Tests
- About 2,000 wrong programs in which a thread reads what the main thread writes, each with a true separation that does not cover it (other bytes, stated before a pointer or index moved, partial overlap, symbolic or empty ends, one arm only, around loops, writes through calls): none accepted. 55 correct programs that master refuses now verify; none is lost. Blocks freed and replaced while a view is out, and mutex storage, were not tried.
- Together with the changes of #8309, #8310 and #8311: `scripts/check.sh` passes (11,657 tests and 5 more); about 5,370 mdtests, examples and design files compared with master a8944eca49, no existing file lost; the raise-lower and fact-stability audits have no new entry.
- Clippy and `rustfmt` pass on this head.
- Not run: the full nightly suite. Of 695 nightly tests picked, 693 passed; the other two, `mixed_width_owned_entry_work_is_independent_of_segment_length` and `expanded_roundtrip_marginal_and_per_source_byte_work_are_logarithmic`, fail on master too.

Not covered: the stated range must still be exactly the bytes the step asks for, so many correct programs with a symbolic index in a loop stay refused, as on master.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
