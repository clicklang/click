# Record what a store kept from before the allocation it ends

`h = malloc(4)`, with `h` a global, made `click verify` panic when the function held an allocation token or had freed something:

```c
int *m = make();   /* produces allocation(result, 4) */
h = malloc(4);     /* panic: a state with staged steps is read ... */
```

## Cause

The allocation is staged, and the store to `h` ends its step. The store records which cells it kept, so that a freed pointer can be followed back across it. That record took its "before" from the state between the allocation and the store.

## Change

The record starts at the last point the path reached, the one before the allocation. It can't be skipped: a build without it accepts the freed-pointer read in the second mdtest.

`h = malloc(4); if (!h) return 1; free(h);` is still refused, now with an ordinary error. Going through a local, `int *t = h;`, verifies.

```text
Design check
- Part: checking of a C store (fast)
- Why this part: it corrects a record the store already makes
- Fast: one lookup of the path's last point, by its key; no scan and no new index. The existing scaling test `a_read_is_followed_before_a_free_without_reading_the_other_frees_or_cells` covers reading the record
- Slow: not touched
- Fact-stable: reads no facts and changes no term
- Failure: a freed pointer is refused as `use of a pointer into a freed allocation`
```

## Checks

`scripts/check.sh` (11,410 + 5 fixture tests), all 359 expansion tests and Clippy passed before the latest merge with master. Of 1,296 generated programs, 648 panicked before and none do now; no program that misuses a freed pointer was accepted. Not run: nightly, cJSON.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
