# Refuse a pointer a comparison found equal to a freed one

```text
Design check
- Part: the equality index behind the freed-pointer check (fast)
- Why this part: every evaluated pointer use must be checked for undefined behavior
- Fast: each freed block is filed once more, under its numeric address; a use makes one more
  lookup for each of the few places the check already asks about
- Slow: none
- Fact-stable: adds no fact and changes no term; it only selects a refusal
- Failure: `use of a pointer into a freed allocation: its value is indeterminate after the free`
```

## Problem

`if (q != p) { free(p); return 7; } free(p);` leaves `q` dangling, but Click still allowed `q`.
It then proved 7 for a program, caller included, that returns 1 at gcc -O3. `requires q == p` was
refused already. A C comparison only says the two addresses are equal as numbers, and the check
asked only for pointers known to be the same.

## Change

A freed block is also filed under its numeric address, and a pointer whose numeric address is
known equal to it is refused. A pointer that provably cannot point into the freed block stays
usable: it can only be at the end of another object. 14 lines added, 1 removed.

## Still accepted

A `q` that may equal `p` when the program never compares them (the general form of row 383).

## Checked

- 20 false programs (a parameter, a field, an array element and a global, each compared in five
  ways) were accepted and are refused. 14 correct ones still verify.
- Clippy is clean. The gate has not run on this head yet.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
