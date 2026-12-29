# Compare loop exits after restoring their locals

Since #8171 a loop with a `break` was refused when its body may move a new block's pointer and it changes a pointer local whose address is taken:

```c
int *m = make();
int *x = 0;
while (j < 2) {
    if (j == k) { x = m; break; }
    j = j + 1;
}
peek(&x);
```

with `loop exits reach different states, so they have no common successor: memory`.

To check that an exit fits the joined state, the checker takes the exit's record of new blocks and then puts the exit's locals back by storing them. Storing a pointer that may be to a new block also records that one may be in memory, which the exit had not recorded, so the two never agreed. The record is now taken after the locals are restored. Nothing else changes: the joined state itself is built as before, and still marks `x` as possibly a new block.

## Design check

- Part: checking of a loop's exits (fast)
- Why this part: it repairs an existing check
- Fast: the same operations in another order; no new read
- Slow: not touched
- Fact-stable: no lowering changes
- Failure: unchanged

## Tests

One mdtest, `a_loop_that_breaks_with_a_new_block_in_an_addressed_local_is_left.md`, which fails on master.

Run on this commit, which is directly on master 6534df660e:

- `scripts/check.sh` passes (11,484 tests), and Clippy with warnings denied is clean.
- `cargo nextest run --lib -E 'test(/scaling_tests/)'`: 2,568 tests pass.
- 7 sets of generated and handwritten programs: 12 more correct ones verify than with master, none is lost, and nothing false is newly accepted.
- `scripts/audit.sh fact-stability`: the same records as master.

Not run: the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
