# Refuse to release a block that one joined arm freed, instead of crashing

```text
Design check
- Part: symbolic execution of `free` and `realloc` (fast)
- Why this part: it is where a release picks its block
- Fast: one more lookup keyed by the block's address; no scan, so no scaling test
- Slow: none
- Fact-stable: reads no fact
- Failure: `cannot free an allocation whose lifetime has already ended`
```

## Problem

`click verify` crashed on this, when the proof rejoins the arms of the first `if`:

```c
int *p = get();
if (error != 0) { free(p); }
if (error == 0) { free(p); }
```

After the join the block is recorded as live, from one arm, and as freed, from the other. `free` looked for a
live block first, then failed an internal check that the block isn't freed. `realloc` failed another one when its
result was compared with null. A `free` through a field crashed too.

## Change

`free` and `realloc` take a block as releasable only if it isn't also recorded as freed. The program is then
refused, as it already was when `p` is a parameter.

The C program is correct, and it still verifies when the proof splits on `error` and proves each case to the end.
Accepting the rejoined form would be a new feature.

## Not affected

A call that consumes the block, an ended local, and a cell holding an ended local's address were already refused
without a crash.

## Checked

On e210a6c77e, one commit on master d072f3b1b0:

- `scripts/check.sh`: 11,356 + 5 tests pass. It took longer than the ten-minute budget on a four-CPU machine.
- Clippy is clean apart from `let_and_return` at `kernel/tests/resource_tests.rs:740`, which is on master.
- The three new tests crash an earlier master (d5098900f2) and are refused here.
- Not run: the nightly suite, and a test for a block that comes from `malloc` in the same function.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
