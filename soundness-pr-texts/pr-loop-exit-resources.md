# Return a loop's resources on exit, or refuse the exit

A loop that declares resources lends them to its body and holds the rest outside. Each way out puts the two back together. Master does this only when the pieces match exactly; otherwise it silently keeps the body's own resources, and the function loses what it held outside the loop. Correct programs are then refused with "missing resource fact":

- The function holds more copies of a counted resource than the loop declares, and the loop spends some.
- The loop declares part of a range the function holds, or returns a range in pieces, and a returned piece cannot be placed beside other memory.

On an earlier master, a later loop could also stop with the panic "missing resource registration at memory input admission". No program was found that master accepts wrongly.

Of 1,413 correct generated loop programs, master refuses 807 and this change refuses none. It accepts none of the 1,377 wrong ones, and neither does master.

Now a declared range or count can be taken out of a larger or divided holding. A returned piece is checked against the memory the loop withheld. Copies of a counted resource are merged into one holding. An exit that still cannot be placed is refused at the loop, with the reason. An exit is put back twice, once by the checked proof and once by the kernel; the second pass now recognizes an exit already put back by its history, so nothing is returned twice.

**Design check**
- Part: resource checking at a loop's exit (fast)
- Why this part: every loop that declares resources needs it, and it decides what the function owns afterwards
- Fast: visits only the facts the body changed. Each returned piece is looked up in the owned-memory index by block. The scaling tests `divided_range_frame_restoration_does_not_visit_unrelated_owners` and `divided_range_frame_restoration_grows_with_the_pieces_alone` cover growth in unrelated owners and in pieces
- Slow: no change
- Fact-stable: lowering is not changed; the fact-stability audit has no new failures
- Failure: "what the loop leaves cannot be returned to the resources held outside it", followed by the cause

Tests: six new mdtests, one unit test and the two scaling tests. In existing unit tests only `is_none()` became `is_err()`, because the function now returns its reason.

Ran, before the last merges of `master`: `scripts/check.sh` (11,779 tests plus fixtures), rustfmt, both audits (same failures as master), and a comparison of 2,321 repository files with master (none different). Clippy reported nothing in this change. No measurable timing change. Nightly was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
