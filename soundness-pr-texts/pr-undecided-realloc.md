# Refuse a pointer equal to one whose realloc is undecided

`click verify` accepted this function, although `p` may already be freed when `k`, which is `p`, is compared:

```c
int *same(int *q);   /* ensures result == q */
int f(void) {
    int *p = malloc(8);
    if (!p) return 0;
    int *k = same(p);
    int *t = realloc(p, 16);
    int r = k == 0;
    if (!t) { free(p); return r; }
    free(t);
    return r;
}
```

`p == 0` in the same place was already refused.

## Cause

Until the result of `realloc` is tested, Click refuses to compare or offset pointers into the old block. That check used only the block's own names, not known equalities, unlike the check for freed blocks.

## Change

Blocks passed to an undecided `realloc` are filed, with their sizes, in the index that already finds the freed block a pointer equals. The two checks share the lookup. When the `realloc` fails, the pointer is usable again.

## Design check

- Part: checking of pointer uses (fast)
- Why this part: every use of a pointer value already asks this question
- Fast: the freed-block index, keyed by the pointer's equality class, gets the undecided blocks too; each is filed once. Scaling test extended: `reallocating_block_lookup_ignores_unrelated_pending_reallocations` (1, 16, 256 pending blocks and equalities)
- Slow: not touched
- Fact-stable: adds no fact and changes no term; it can only refuse
- Failure: ``use of a pointer into a block that `realloc` may have freed``

## Checks

`scripts/check.sh` passed before the latest merge with master, and so did all 359 expansion tests and Clippy. A scaling test changed after that; the heap scaling tests and Clippy were rerun. In 1,110 generated programs, 15 misuses were accepted before and none are now, and no correct program was lost. Not run: nightly, cJSON, the audits.

## Not covered

The index keeps one block per equality class. If a contract relates a freed block to one whose `realloc` is undecided, only the freed one is found.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
