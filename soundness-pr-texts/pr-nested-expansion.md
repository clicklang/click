# Keep the steps after an inner case after it in expansion

`click expand` wrote a proof that Click then refused:

```
if n == 7 {
    step_until(function.exit);
    fold(cell(o));
    if o == p { } else { }
    fold(cell(p));          // expansion moved this into both arms above
}
```

Expansion merges each outcome's steps into the arms of the source `if`. It added
them one at a time at the arm's leaves. Once the inner `if` was added, every later
step went into its arms, where `close()` has no goal. The steps now stay in their
written order. The same holds for `cases`.

Only the text that expansion writes changes. Verification of written proofs is
the same.

Regression: `steps_after_a_nested_case_at_function_exit_stay_after_it`. It
expands `an_outer_case_keeps_memory_after_an_undecided_case_at_function_exit.md`,
the one failure of the nightly expansion audit, and verifies the result.

`scripts/check.sh`, Clippy and the full expansion audit passed before the latest merge with master: 34,729 sites, no failures. The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
