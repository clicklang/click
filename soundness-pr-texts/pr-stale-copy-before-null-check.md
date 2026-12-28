# Refuse a pointer copied before its null check once its block is freed

`click verify` accepted this function, although `h == 0` uses a freed pointer:

```c
int *h;
int f(void) { int *t = malloc(4); h = t; if (!t) return 9; free(t); return h == 0; }
```

With `h = t` after the null check, it was already refused.

## Cause

The result of `malloc` has one name until its null check. On success the block gets another, and only locals holding the result are moved to it. A global, a memory cell, a struct field, a call's result or an integer copy keeps the first name, which nothing tied to the freed block.

## Change

Both names carry the same allocation number. The index that finds the freed block a pointer equals now files each freed block under both. The check for a block whose `realloc` is undecided asks for both too.

The first name still can't be used to free or write the block: `h = malloc(4); if (!h) return 1; free(h);` stays refused.

```text
Design check
- Part: checking of pointer uses (fast)
- Why this part: every use of a pointer value already asks this question
- Fast: the freed-block index, keyed by the pointer's equality class, gets one more entry per freed block; the `realloc` check does one more keyed lookup. Scaling tests extended to ask by the first name: `a_freed_pointer_query_through_an_equality_ignores_its_class_and_other_frees` (16, 64, 256) and `reallocating_block_lookup_ignores_unrelated_pending_reallocations` (1, 16, 256)
- Slow: not touched
- Fact-stable: adds no fact and changes no term; it can only refuse
- Failure: `use of a pointer into a freed allocation`, or the existing refusal while a `realloc` is undecided
```

## Checks

`scripts/check.sh` (11,410 + 5 fixture tests), all 359 expansion tests and Clippy passed before the latest merge with master. In 834 generated programs that store the pointer and free the block in one function, no misuse is accepted any more and no correct program was lost. Not run: nightly, cJSON, the audits.

## Not covered

- `k = id(p); t = realloc(p, 16);` then `k == 0` before `t` is tested: that check doesn't use equalities.
- A global that a loop pass or a callee leaves freed, read on the next pass, after the loop or in the caller. This happens wherever the store is, and `docs/concepts/undefined-behavior.md` already describes such reads as untied.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
