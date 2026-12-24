Title: Correct 14 field types in the linux-rbtree size proofs
Base: 35cd6f6597 (master)
Apply: `git am field-types.patch`

---

Fourteen resource fields in the generated linux-rbtree size proofs hold
`struct rb_node *` values but were declared `int32*`. Since #7529 Click checks
the pointer type of a value folded into a field, so it refuses these proofs. Each
field now has the type of the pointer it holds: 14 one-line changes in 7 files
under `integrations/linux-rbtree`. No C, claim, tactic or verifier code changes.

`integrations/linux-rbtree/check-augmentation.py`, with a release build of
35cd6f6597, running every proof instead of stopping at the first failure:

| | Verify | Fail |
|---|---|---|
| Before | 30 | 15 |
| After | 38 | 7 |

The script itself still exits with a failure, because seven proofs fail for
causes older than #7529. They are not addressed here:

- `erase_repair`: the arms of a proof `if` end at different program points, so
  they cannot rejoin.
- `erase_bridge`: `solve` runs out of its work budget.
- `insert_flip_chain`, `insert_flip_single`, `insert_flip_mirrored_single`,
  `insert_flip_double`, `insert_flip_mirrored_double`: `rewrite` no longer finds
  `address(parent) & 1u64` in the goal.

Not run: `scripts/check.sh`, unit tests and clippy. The unit tests that read this
folder load `rbtree.click`, and none names one of the seven changed files.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43LMvRHJGcx4yU2eeo3
