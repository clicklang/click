# Refuse a local that a loop pass may have left freed

```text
Design check
- Part: symbolic execution, loop heads and exits, and the freed-pointer check (fast)
- Why this part: every evaluated pointer use must be checked for undefined behavior
- Fast: up to three walks over the loop body find the pointers a pass may leave freed; a use is one lookup
  keyed by the pointer's block. Scaling tests `finding_overwritten_locals_is_linear_in_the_body`
  and `reads_through_pointers_visit_each_local_once`, at 16, 64 and 256 locals
- Slow: none
- Fact-stable: adds no fact and changes no term; it only selects a refusal
- Failure: `use of a pointer into a freed allocation`, or `the next pass of the loop may read
  the local `z`, which this pass leaves pointing into a freed allocation`
```

## Problem

A loop gives each local it assigns an unknown value at its head and exit. If a pass left `z`
pointing into a block it had freed, nothing remembered that, so `z` was usable in the next pass and
after the loop. Click then proved results that compilers don't give.

## Change

- At the loop head, a pointer is marked as possibly freed if every pass assigns it before anything can
  read it, or if its address is taken and some path through the pass ends by freeing it. A call frees
  the argument whose allocation its contract consumes.
- Any other pointer the loop assigns may not end a pass freed.
- After the loop, the mark stays only if some pass, or the way in, left the pointer freed. A pass
  that ends with the value it started with doesn't count, also when it went through an inner loop:
  each mark records which loop heads it depends on.
- A `do ... while` or a `break` leaves from the end of a pass, and its exit keeps few of the pass's facts. A
  pointer that one of them equates with a freed one, such as `*x == old(*x)` in a call's contract, is marked there.
  Scaling test `recording_equal_freed_pointers_is_linear_in_the_exits_facts` (16, 64, 256).
- A join of branches keeps the marks of each branch.

A local with no value at the loop head needs no mark: reading it is already refused as a read of
uninitialized storage, also through its address.

Reads in invariants, `owns` clauses and effect clauses count as reads. A load of a pointer counts as a
read of every local whose address is taken and that the pass hasn't assigned yet. These choices only
decide which refusal applies: a pass that leaves an unmarked pointer freed is refused at its end. The calls
that free are found in the function environment. Proofs always supply it; only unit tests build a loop head without
one. With the lookup turned off, 300 random loops gave no false program accepted, and 4 more correct ones refused.

It is about 1,000 net source lines, 811 of them in one new file. About 640 are the rule itself, and about 60 cover
loops left from the end of a pass. The other 300 keep
correct loops that the rule alone loses: those that use a local whose address is taken, or free it in a call or an
inner loop. The work grows by
less than 0.2% in most loops tried, and by at most 2.4%, for 32 pointers set in the innermost of
three nested loops.

## What is lost

Correct programs where a pass leaves a pointer freed and the next pass never really uses it:

- the pass sets it through a pointer: `*slot = 0;`, `*slot = m; free(m);`, or `*slot = get(); drop(*slot);`;
- the next pass reads it only under a flag (an invariant that states the flag doesn't help) or in a branch that never runs, or only the last pass
  frees or resets it;
- a later loop resets it, since that loop may run no pass;
- the next pass only copies it.

In 500 random loops built around locals whose address is taken, 10 of the 356 correct ones are
lost, and none of the 144 false ones is accepted (91 are today). An earlier version lost 70, and 28 of
those freed nothing.
A second worker counted the correct programs that Click accepts today and this change refuses:

| Programs | Lost | Lost in an earlier version | False accepted: today | With this change |
|---|---|---|---|---|
| Random loops, 2,729 correct | 135 (4.9%) | 240 | 695 of 1,088 | 0 |
| Loops with calls that free, 1,420 correct | 80 (5.6%) | 215 | 583 of 896 | 0 |
| Loops that free nothing, 1,494 correct | 0 | 26 | none | none |

One more shape is lost: a pass fills a local through its address and frees it, `*h = get(); free(*h);` with `h = &x`.
The next pass overwrites `x` before reading it, but only a write to `x` by name counts as that.
`x = get(); free(*h);` verifies. In another worker's set, 12 of 80 correct programs that use an address-taken local
are lost, all of this shape.

The counts in the table are from 762f8f2cfd. Programs that only copy a freed pointer were counted apart, on an earlier
version: 80 of 124 and 58 of 90 were lost.

A third worker tried loops in C++ and Rust: of 406 false C++ programs, 212 are accepted today and none with this
change, and none of 416 + 26 correct programs is lost. cJSON (33 of 33) and json-c (16 of 16) still verify.

## Still accepted, and a compiler can give a wrong result

- A block that both arms of an `if` free through `&d`, with the arms joined by `branch`:
  `if (c) { drop_at(&d); } else { drop_at(&d); }`. The join forgets that `d` was freed, in a loop's body or
  outside any loop. That is row 412, with its own fix after this one.
- `z = p` inside the loop, then `free(p)` after it.
- A struct field, `y.p`, or a global that a pass leaves freed.
- A local that a call inside the loop leaves freed, when the call's contract doesn't say so.
- A pointer to a list's first node, used after a call or loop has freed the list.

## Checked

On ce14c2b812, over master d072f3b1b0:

- `scripts/check.sh`: 11,359 tests passed, then the 5 that run apart. The 64 nightly scaling tests pass too.
- Clippy, all targets, warnings refused: one error, `let_and_return` at `kernel/tests/resource_tests.rs:740`. It is on
  master already (#8107) and has its own one-line fix. Nothing else.

On 762f8f2cfd, the same change over the earlier master 524b18f183 (not repeated since):

- `fact-stability` audit over the 698 proofs whose tests mention `free` or `realloc`: 0 of 56,010 differ.
- `raise-lower` audit over the same proofs: 11 of 11,665 facts fail, and the same count fails with a master
  build (d5098900f2) on the same files.

Not run: the rest of the nightly suite, the red-black tree and the Bitcoin proofs.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
