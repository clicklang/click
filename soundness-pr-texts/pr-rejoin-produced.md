# Rejoin memory a call consumed and gives back

Click refused correct programs that pass part of an array to a call which consumes it and produces it again, and then use the whole array:

```c
refill(a + 4, 1);   /* consumes cells[0..count]; produces uninitialized(cells[0..count]); */
use(a, 6);          /* missing resource fact `owns a[0..6]` */
```

Nothing false was accepted. #8140 made this more visible: it rejoins an array after a call that borrows part of it, which closed arrays that an earlier call had left in pieces, and a piece given back later could not be joined to the closed array. The simple form above was already refused before #8140.

## Changes

- The memory a call produces now goes through the same bounded rejoin as the memory it borrows.
- It comes back written the way the caller held it. A call given `a[1..5]` as `a + 1`, or through an equal pointer, gives back `a[1..5]`. A piece that rejoins nothing keeps the name the call used.
- A joined array holds both a cell given back unwritten and the cells beside it. A range is now shown not to hold that cell by the bounds of the cell's index, on either side of it. Before, only one side was checked.
- Two pieces that one contract produces side by side stay two where they meet at a symbolic index (`produces p[0..n]; produces p[n..8];`).

Design check
- Part: call checking and resource context (fast).
- Why this part: every call that returns memory does this, with no proof text.
- Fast: each produced piece makes the same fixed number of lookups as a borrowed one, by its start and end; the names come from the call's own consumed inputs, and restating a range reads only that range and the one it was taken from. `a_returned_element_rejoins_its_array_without_scanning_other_owners` measures 4 to 256 unrelated owners, with and without a second name.
- Fact-stable: no lowering changes.
- Failure: the existing "missing resource fact" and "holds its range as initialized" messages.

## Effect

Compared with master e8f845681a:

- 7,000 random programs: none of the 4,030 false ones is accepted. 412 more correct ones verify and 18 are newly refused.
- 10,222 existing proof files: every one that passed still passes, and one existing `fail` test is refused with another message (below).

The losses come from an older gap with arrays that have two names: `touch(d + 5); return d[3];` with `d == a` and `a[3..6]` held is refused on master too. They passed only because an earlier call had left the array in pieces.

## A changed expected message

`an_open_resource_does_not_restate_a_fact_a_call_changed_in_a_piece` is a soundness test. It opens `r(s)`, whose body says `s[0] == 1`; `hide` takes `s[0]` out, and `back` returns it as 2. The test then observes `r(s)` and claims that the result is 1. It is still refused, but with another message, so its `expect` line changes in a commit of its own:

- Before: `its body is not held here`. `s[0]` stayed apart, so `observe` was refused.
- Now: `` `ensures result == 1` failed ``. The body is whole again, so `observe` is allowed.

The old fact cannot come back that way. `observe` on an open resource whose body is held whole states nothing about a cell that a call has changed, as master already does after a call that borrows the cell. `s[0] == 2` is among the known facts when the claim is refused. 48 variants tried to use the old fact: six ways for calls to take and return the cell, with and without `ensures p[0] == 2`, each with no observation, with one, and with one followed by `have *s == 1`, or by `have s[0] == 1` and `have 1 == 2`. All are refused, and 12 programs of the same shape that claim the true value, 2, verify. `an_open_resource_does_not_restate_a_fact_its_body_lost` still covers the old message.

## Tests

Six new mdtests. Three pass: the array rejoins at a constant index, at a variable one and through another name; a range given back in two pieces keeps the caller's name; a range beside a cell given back unwritten stays readable. Three are refused: a call gives back only part; a range given back in two pieces does not grow; a range may hold a cell given back unwritten. The scaling test above covers the second name.

Checks run: `scripts/check.sh` passes (11,393 tests, then the 5 gate suites), except the Rust Charon suite, which was skipped. It took 28m50s, including the build, on a machine that was running other work. The 2,573 scaling tests, Clippy and formatting pass. The fact-stability audit has 0 failing of 1,024,097. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
