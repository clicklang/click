Title: Expand an implicit tail after a split whose arms all returned

Design check
- Part: slow (`click expand`); `verify` is unchanged
- Why this part: it changes only where a selected tail's checked steps are written
- Fast: none. The one new walk counts the script's own tactics, once per finished proof, and runs only when an expansion was requested
- Slow: no new search; expansion writes the last split with each arm's own steps; every form it writes already exists
- Fact-stable: lowering is not touched
- Failure: unchanged; an expansion that does not verify is still refused

`click expand --in-place file.click:<closing brace>` failed on an ordinary proof:

```c
int32_t f(int32_t x) { if (x < 0) { return 0; } return 1; }
```
```click
int32 f(int32 x) { ensures x < 0 implies result == 0; } by {
    if x < 0 { step_until(function.exit); } else { step_until(function.exit); }
}
```

It reported "expanded proof did not verify (report this as a bug)". There were two causes.

1. **Wrong place.** The implicit tail was written after the last tactic in the flat list of the script's tactics. When the script ends in a split, that is the last tactic of the split's last arm, so the steps for every path landed in one arm. After a `loop`, they landed in the loop's body. Some of those outputs still verified, because the new script's own implicit tail quietly did the missing work.
2. **No place after the split.** When every arm has returned, nothing may follow the split, so the steps cannot simply be appended either.

The tail now goes after the whole last tactic. If nothing may follow that tactic, the split itself is replaced by the split from the claim's already checked certificate, the same text `--claim` prints for it.

**What a user will notice:** in the second case the arms' own steps are expanded too (`step_until` becomes `step()`s), and a comment inside the split is lost, as with `--claim`. Tactics before the split stay as written.

Tests: one gate test for the reported shape, and one nightly test for nested `if`, `cases`, a split after execution ended, and the batch rewriter.

Checked (the first item on the pushed head; the next two just before `master` was merged in, with the 13 rerun after):
- `scripts/check.sh` with Charon: exit 0 (11,225 + 5 tests), over the ten-minute budget on this machine. Clippy and `--docs-only` clean.
- All 1,056 expansion tests, nightly ones included; 13 of them needed the nightly time limit.
- The 1,023 script-closing braces in `mdtests/`, before and after: 128 newly expand, 362 still do, none stopped. The other 533 are refused as before: 353 in fixtures that expect a refusal, 173 scripts with no tail to select, and 7 for causes not addressed here (5 tails that never run, 2 proofs whose written tactics fail the recheck).
- Not run: the rest of the nightly suite, and `integrations/cjson/cjson-utf16-literal-to-utf8.click`, which needs `cJSON.c`.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
