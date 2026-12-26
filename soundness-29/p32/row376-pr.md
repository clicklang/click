Record a callee's free beside an allocation the caller keeps

A call that consumes an allocation and returns none has freed it. Click missed this when the caller kept another allocation: it compared the consumed block with every allocation the caller still held, couldn't rule out that they were the same block, and left the free unrecorded. The freed pointer then stayed usable.

Click proved `result == 7` for this program. gcc returns 1 at `-O2` and `-O3`.

```c
void drop(int *x) { free(x); }
int f(int **a, int *p, int *r, int *s) {   /* s == r; the caller keeps p's allocation */
    drop(r);
    int *q = malloc(4);
    if (q == 0) return 7;
    int *t = s;
    if (s == q) t = q;
    *q = 1;
    if (s == q) *t = 7; else *q = 7;
    ...
```

The caller held both allocations at once, so they are different blocks. An allocation the caller keeps unfolded no longer counts as a possible continuation of the consumed one. Allocations the call returns are still compared, and so are those inside a resource the caller keeps folded.

**Still open.** The same program is accepted when the kept allocation is inside a folded resource, such as `holder(h)` owning `allocation(h->d, 4)`. The existing test `preserved_fold_can_continue_an_allocation_loaded_from_another_block` relies on that comparison.

Design check
- Part: resource transfer at a call (fast)
- Why this part: every call that consumes an allocation decides here whether it was freed
- Fast: one exact membership lookup per allocation in the frontier already selected for this call; no new scan, so no new scaling test
- Fact-stable: reads no new facts and changes no terms
- Failure: `use of a pointer into a freed allocation`

**Tests**
- `a_call_frees_a_block_beside_one_the_caller_keeps.md`: the program above, refused
- `a_call_returns_the_allocation_it_was_given_beside_a_kept_one.md`: a call that returns the allocation, still accepted

Checked on f7a2f92133
- Gate with Charon: passes, including all 5 fixture suites.
- Clippy: the only 3 errors are in test files this change does not touch (`tests/rust_import/generic_layouts.rs`, `initialization_record_tests.rs`); master has them too.
- Fact-stability audit on the 613 mdtests that use `free` or `realloc`: 0 failing of 50,943. Raise-lower audit on the same files: 8 differences, at the same places as before.
- No correct program tried is newly refused.
- Not run: the nightly suite, the whole-repository audits, cJSON and json-c.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
