# Rebuild the ownership footprint once after a normalization

```text
Design check
- Part: resource normalization (fast)
- Why this part: every contract boundary normalizes the resources it constructs.
- Fast: no new read. The footprint is prepared once, after the last change, instead of after each removed piece. Test `normalization_prepares_only_the_final_footprint` at 4, 16 and 64 pieces.
- Slow: not touched
- Fact-stable: no lowering or evaluation of terms changes
- Failure: unchanged
```

Joining adjacent pieces removes each of them from the context. Since #8065, every removal also rebuilt the ownership footprint of the pieces still left, and one more rebuild followed the last change. The intermediate ones were never read.

All overlap checks read the same prepared footprint. It is stored in the immutable set it describes, and reading one that was not prepared panics, so a stale answer is not possible. `a_removed_piece_leaves_the_prepared_footprint` checks that a removed piece no longer blocks its range and that the joined range still does.

This repairs the nightly test `checked_transition_projection_ignores_unrelated_caller_frame` with its limit unchanged.

## Validation

On d5098900f2: the full gate passed (11,330 + 5 tests), as did kernel Clippy with warnings denied. Of the kernel's nightly scaling tests, eight still fail; all eight fail on master too, and other changes address them. The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
