Record a callee's free beside a fold the caller keeps

A call that consumes an allocation and returns none has freed it. Click still missed this when the caller kept a folded resource that owns another allocation: it compared the consumed block with the one inside the fold, couldn't tell whether they were the same, and left the free unrecorded. The freed pointer then stayed usable.

Click proved `result == 7` for this program. gcc returns 1 at `-O2` and `-O3`.

```c
struct holder { int *d; };
void drop(int *x) { free(x); }
int f(struct holder *h, int *r, int *s) {   /* s == r; the caller keeps holding(h), which owns h->d's block */
    drop(r);
    int *q = malloc(4);
    if (q == 0) return 7;
    int *t = s;
    if (s == q) t = q;
    *q = 1;
    if (s == q) *t = 7; else *q = 7;
    int x = *q;
    free(q);
    return x;
}
```

The caller held both allocations at once, so they are different blocks. An allocation the caller keeps, folded or not, now continues the consumed one only when it is proven to be the same block. This replaces the rule from #8014, which treated folded and unfolded allocations differently. Allocations the call returns are compared as before.

Design check
- Part: resource transfer at a call (fast)
- Why this part: every call that consumes an allocation decides here whether it was freed
- Fast: the allocations already selected for this call, one step each; one membership lookup per allocation is removed. The existing scaling test `consuming_call_does_not_expand_unrelated_folded_allocations` passes.
- Fact-stable: reads no new facts and changes no terms
- Failure: `use of a pointer into a freed allocation`

**Tests**
- `a_call_frees_a_block_beside_a_kept_fold.md`: the program above, refused
- `a_kept_fold_is_unchanged_by_a_call_that_frees_another_block.md`: a call that frees one block while the caller keeps and uses another fold, accepted
- No existing test changed.

Checked on 4354cbe10b
- Gate with Charon: passes. It ran past its ten-minute budget on this machine.
- Clippy: clean.
- Fact-stability and raise-lower audits on the mdtests that use `free` or `realloc`: no fact-stability failures; raise-lower has the same 8 differences as before.
- No correct program tried is newly refused. The hand-written callers include list push, nested folds, a loop, `realloc`, moved blocks and counted units.
- The gate and audits ran before a one-word correction to a test's prose; that test was rerun after it.
- Attacked with 714 false and 609 correct generated programs: no false one is accepted (master accepts 316) and no correct one that master verifies is lost.
- cJSON: 33 of 33 proofs pass, +175 work units on 170 million.
- Not run: the nightly suite, the whole-repository audits and json-c.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
