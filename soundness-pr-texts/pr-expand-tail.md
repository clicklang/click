Title: Expand implicit tails after a split or a one-line `have`

Design check
- Part: slow (`click expand`); `verify` is unchanged
- Why this part: it changes only where a selected tail's checked steps are written, and how
- Fast: none. The one new walk counts the script's own tactics, once per finished proof, and runs only when an expansion was requested
- Slow: no new search; every form it writes already exists
- Fact-stable: lowering is not touched
- Failure: unchanged; an expansion that does not verify is still refused

`click expand --in-place file.click:<closing brace>` could fail on an ordinary proof with "expanded proof did not verify (report this as a bug)":

```c
int32_t f(int32_t x) { if (x < 0) { return 0; } return 1; }
```
```click
int32 f(int32 x) { ensures x < 0 implies result == 0; } by {
    if x < 0 { step_until(function.exit); } else { step_until(function.exit); }
}
```

1. **After a split.** The implicit tail was written after the last tactic of the split's last arm, so inside that arm; after a `loop`, inside its body. It now goes after the whole split. When every arm has returned, nothing may follow the split, so the split is replaced by the one in the claim's already checked certificate, as `--claim` prints it.
2. **After a last `have P by close();`.** The tail was written into the `have`'s own proof, as `by { close(); step(); }`. It now follows the `have`.
3. **Parentheses, a separate commit.** #8026 writes a chain of one precedence level with one pair. An operand of a tighter level still kept its own, so `((a >> 1 | 1u64) >> 1 | 1u64)` was written two pairs deep per level where its source has one, and could pass the parser's limit of 16. Proof text written to a file now leaves out that operand's pair. The limit is unchanged, and so is every message.

**What a user will notice**
- Where a split is replaced, its arms' own steps are expanded too (`step_until` becomes `step()`s), and a comment inside it is lost, as with `--claim`.
- An expanded proof can contain `a + 1u64 & b` without a pair.

No checked-in proof, fixture or existing test changes. `docs/concepts/expansion.md` gains one paragraph on expanding a tail.

Checked:
- `scripts/check.sh` with Charon: exit 0 (11,240 + 5 tests), over the ten-minute budget on this machine. `--docs-only` passes.
- Clippy: one error, already on `master` (a needless `u32::try_from` at `claims.rs:4001`, not touched here); clean with that lint allowed.
- 687 nightly expansion, raise-lower and diagnostic tests.
- The 1,023 script-closing braces in `mdtests/`: the split fix makes 128 more expand, the `have` fix 2 more, and none stopped. The parentheses change alters one output, which still verifies.
- cJSON: all 33 functions verify. The two expansions of `cjson-utf16-literal-to-utf8.click` that failed before now succeed, and each written file verifies.
- Not run: the rest of the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
