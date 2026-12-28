# Measure a quotient's cell read at two sizes

`a_fold_reads_a_quotient_of_a_kept_cell_beside_unrelated_resources` verified a function beside 4, 16 and 32 more resources. That took close to its 30-second limit, and it timed out on busy machines. The middle size was printed but never checked.

It now measures at 2 and 16. The range is half as wide, so the growth it allows is halved too, from an eighth to a sixteenth. The check is no weaker: the read costs 35 units at every size from 1 to 32, and planted costs of one unit per 1, 2, 4 and 6 resources held all fail the new test.

Alone, it takes 8.6 s (about 20 s of verifying before). Test only; no verifier change. Ran this test and `cargo fmt --check`; no full gate.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
