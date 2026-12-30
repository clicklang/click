# Rejoin memory a call gives back with the array it came from

A call that took part of an array through a second pointer left the array in pieces, so the next use of the whole was refused:

```c
set(d + 1, 3);      /* the caller owns a[0..n] and requires d == a */
sum(a, n);          /* cannot supply `views a[0..n]` at this call */
```

Under one name, borrowed memory (`owns`) already rejoined. Memory a call `consumes` and `produces` did not at a variable index.

## Changes

- A range a call gives back rejoins what the caller held beside it, also when the call was given it through an equal pointer or one a constant distance away. It comes back under the name the caller held it by.
- At a variable index, only a range given back exactly as it was taken rejoins. One given back in pieces or in part keeps the edges the contract names, so an access at such an index finds its piece.
- Whether the bytes are written is what the call says of them, never what the caller held before.
- A place at a variable index is found by the constant bounds the facts give the index: with `1 <= i and i <= 3`, `a[i]` is in `a[0..4]`, whatever other pieces are held.
- A pointer passed to a call owed its bound in the piece written over its base, even where the facts put it outside that piece. The ordinary check, which reads every piece, now decides.
- An empty piece, `a[i..i]`, no longer hides the piece that starts at the same address. A range with the same term at both ends is not filed as a supplier; it was already granted without a holder.

## Design check

- Part: call effects and the memory index (fast).
- Why this part: every call gives its memory back here, with no proof text.
- Fast: each returned piece looks up its neighbours by its two edges, and the caller's range by the object it was taken from. A bounded index is one interval lookup. `calls_through_pointers_into_pieces_scale_near_linearly` (2 to 16 calls, names and pieces together) and `stores_at_variable_indices_into_pieces_scale_near_linearly` (8 to 64 pieces).
- Fact-stable: lowering is unchanged; facts only choose which held piece an access uses. The audit has 0 failing of 932,435, with the same 96 tracked refusals as master.
- Failure: the existing "missing resource fact", "holds its range as initialized" and "pointer arithmetic left the pointed-to object" messages.

## Effect

Compared with master a6adc45a52:

- 7,000 random programs with a known answer: correct ones that verify go from 2,450 to 2,706. Seven are lost, and no false one is accepted (4,030 false).
- 3,427 programs that use one array through several names: 1,352 to 1,425, two lost, no false one accepted.
- 61 false programs in which a call gives bytes back unwritten through a second name: all refused.
- All 10,665 proof files in the repository: none that verified is now refused. The five that change verdict are new tests of this change.

The nine lost ones all use two names for the array, and none is lost in its one-name form. All verify with one change in the contract or the proof:

- a value read through a second name after two or more calls: state it after the last call, `have d[2] == g;`. Without it the last step's search can run out of its budget, as it already does on master where the array is held in one piece;
- an array held as `p[0..n]` with `n == 8`, used through two names: write `p[0..8]`;
- a constant place read through the second name after a call took a part at a variable index: own the array in the contract by the pointer that reads it, `d[1..5]`.

## Tests

- Mdtests for arrays that rejoin under one name and two, at constant and variable indices, and for pieces that keep their edges. Counterparts that must fail: a range that would grow, one given back in part, bytes given back unwritten under either name, an index that may fall between two pieces, a pointer past every piece, and a place in an empty piece.
- The two scaling tests above.
- **One existing test changes**, `an_open_resource_does_not_restate_a_fact_a_call_changed_in_a_piece`. It must still fail, with another message. The body is whole again after the call, so it can be observed, and the false claim itself is now what fails instead of "its body is not held here".

## Checks

All on the commit before the merge with today's master (`743dda6a25`, master `a6adc45a52`); on the merge, Clippy, and CI runs the gate.

Clippy and `scripts/check.sh` pass (11,616 tests). 238 scaling and memory tests pass by name, the nightly ones among them. The full nightly suite was not run. The raise-lower audit goes from 24 failing to 23.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
