# Leave storage only one loop exit wrote unwritten after the loop

`click verify` accepted programs that read memory which only one exit of a loop had written:

```c
int pick(int c) {
    _Bool v[2];
    v[0] = 1;
    int i = 0;
    while (i < 2) {
        if (c) { v[1] = 1; break; }
        i = i + 1;
    }
    int a = v[1];   /* never written when c is 0 */
    return a;
}
```

`ensures result == 0 or result == 1` was proved. Compiled with gcc -O0, `pick(0)` returned 90. A function could also hand unwritten memory back to its caller as written.

Where loop exits meet, each cell they hold differently got a store of an unknown value, and a store marks its bytes as initialized. This came in with 9febb6bd8e (#8068); its parent refuses these programs.

Bytes not known to be initialized at every exit now get the existing "write of unknown bytes" step instead. It caches no value and records no initialization.

```text
Design check
- Part: loop exit join, checked execution (fast)
- Why this part: it replaces the step the join already recorded there
- Fast: per differing cell, the cell map and the initialization record, both keyed by the cell's address; no new
  collection is scanned. No new scaling test: the number of steps is unchanged
- Slow: none
- Fact-stable: which kind of write is recorded depends on the memory alone, not on facts
- Failure: the existing refusals, "read of uninitialized storage" and "produces ... as initialized memory, but has
  not initialized every byte of it"
```

## What is lost

A local filled by `memset` or `memcpy`, then written at one exit, then read at that element. It passed only since #8068, and Click refuses the same read when there is no loop.

## Testing

Two regressions that master accepts (an array element, and `consumes uninitialized` / `produces`), and a correct program that still passes. `scripts/check.sh`, Clippy on all targets and the docs check passed before the latest merge with master. The nightly suite and `scripts/audit.sh fact-stability` were not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
