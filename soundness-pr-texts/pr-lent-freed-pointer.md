# Remember a freed pointer in a cell a call only reads

```text
Design check
- Part: symbolic execution of a call (fast)
- Why this part: every evaluated pointer use must be checked for undefined behavior
- Fast: a call already records the resources it leaves unchanged for its caller. This adds the owners of what
  it lent with `views`, from the list the call's plan already holds. One insert per lent owner. No scan, no search
  and no new scaling test
- Slow: none
- Fact-stable: adds no fact and changes no term; it only selects a refusal
- Failure: `use of a pointer into a freed allocation`
```

## Problem

```c
drop(slot, block);      // views slot[0..1]; consumes block[0..4]; consumes allocation(block, 16)
return slot[0] == 0;    // slot[0] == block, which is freed
```

Click accepted this. A call records which cells it leaves unchanged for its caller, so a pointer read from one after
the call is the pointer it held before. Cells the caller lent with `views` were left out. If the call freed a block
and wrote nothing else, the lent cell was read as an unrelated pointer.

## Change

Lent cells are now in that record. It is 9 net source lines, in `src/kernel/functions.rs`.

## Checked

On 80b00eb442, over master f77ae569a6:

- `scripts/check.sh`: 11,478 tests passed, then the 5 that run apart. Clippy is clean.
- Fact-stability audit, on the mdtests that mention `free`, `realloc` or `allocation(`: 0 of 73,958 fail.
- Raise-lower audit on the same files: 4 of 16,061 facts fail, none in this change's new tests.

The same change on master 11bbb1953e, compared with that master:

- Every mdtest and `examples/**/*.click` file, 9,614 in all: one verdict differs, the new failing regression.
- 2,400 correct random programs with a cell read after a call that frees: none is lost. 1,889 verify with and without the change, and 511 are refused both ways. Of 600 false ones, 459 that master accepts are now refused, and 141 were already refused.

Not run: the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
