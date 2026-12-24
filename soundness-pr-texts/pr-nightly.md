Fix two test failures and one stale sentence found by the nightly run.

**Audit deadline test.** `audit_run_deadline_prints_summary_and_resume` runs the audits with a 1 ms limit and required that `--start-at` never appear when no cursor was given. Two of the audits can hit that limit before they start their only file, and then they correctly print a resume command with `--start-at`. So the test failed on a busy machine. It now checks each audit's own resume command:

- The expansion audit must print exactly one, repeating a given cursor and naming none otherwise. Another audit's `--start-at` no longer satisfies this check.
- The other two may print one, and it must name that file.

**Nested enum test.** `nested_enum_match_keeps_the_projection_until_its_last_test` builds an export by hand and called its option type `Outer`. Since #7869, enums are looked up by their generated instance name, so the test now uses that name.

**Documentation.** `verification-efficiency.md` now says what happens to memory an external function's description produces, as #7892 tests: Click refuses an overlap the facts establish, admits the output when its index covers every held owner and none is known to meet it, and otherwise asks for an explicit separation.

Tests and documentation only; no verifier change.

**Checks.** On `b154f537e3`, `scripts/check.sh` passes (11,018 + 5 tests, exit 0; over the ten-minute budget on this 4-core machine), and so do the docs gate and both changed tests by name with nightly tests enabled.

The deadline test was also repeated on a 4-core machine with 12 busy loops, using the nightly's `opt-level=1` build, one master merge earlier (`67deb50a00` plus these commits): the old test passed 6 of 30 runs and the new one 30 of 30. In a default unoptimized build under the same load it still fails, 29 of 30 runs. The two repeated to see why hit the file's existing 15-second containment limit, because one `click audit` run already takes about 11 seconds there with no load. That limit is unchanged.

The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
