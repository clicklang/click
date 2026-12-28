# Look a thread's completion right up once when joining it

```text
Design check
- Part: resource tracker (fast)
- Why this part: every join checks that the handle's completion right is held exactly once
- Fast: one read of the exact-fact index, keyed by the completion fact. Scaling tests `joining_a_named_invocation_ignores_other_calls_of_the_same_worker` (1, 4, 16 readers) and `joining_a_named_invocation_among_256_other_readers` (1, 16, 256)
- Slow: not touched
- Fact-stable: no lowering change
- Failure: refusals and their messages are unchanged
```

Joining a thread asks whether exactly one owned occurrence of its completion right is held. The code found that occurrence, then looked up its identity and its stored fact, and all three callers threw those away. Every entry listed under a fact holds an equal fact, so the key already says whether it is owned and the number of entries says whether it is unique. The three callers now ask only that, with one lookup. The function that returns the occurrence keeps its behavior and shares the lookup.

This repairs the nightly test `joining_a_named_invocation_among_256_other_readers`, which was over its bound. The bound is unchanged.

| Other readers | 1 | 16 | 256 |
|---|---|---|---|
| Lookups before | 22 | 67 | 135 |
| Lookups now | 19 | 58 | 114 |
| Allowed | 19 | 67 | 115 |

A throwaway run at 512, 1,024 and 2,048 readers gave 128, 142 and 156: 14 more per doubling, so growth is logarithmic. The test allows 12 per doubling, so it would not pass at those larger sizes, and at 256 it passes by one lookup.

## Testing

These ran before the latest merge with master. `scripts/check.sh` and Clippy pass; all 2,343 kernel scaling tests pass, nightly ones included; the examples pass; all mdtests, nightly included, pass except two whose expected text #8132 has since corrected. Not run: the verifier crate's nightly scaling tests and the C and Rust integrations.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
