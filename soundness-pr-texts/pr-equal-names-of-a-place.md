# Find a held piece of an array by any equal name of its place

Click refused many correct programs that use one array through two pointers:

```c
set(d + 4, 1);      /* the caller owns a[0..5] and requires d == a */
return d[2] == 3;   /* missing resource fact `views d[2]` */
```

The same happened with `d == a + 1`, in calls, reads, writes and pointer arithmetic. The way round was to name the array by the pointer that the program uses, or to change the C.

It also closes a soundness gap: master accepts a comparison with a freed pointer that was stored across part of a cell (the two pointer searches below).

## Changes

- A held piece is also selected by its place from an equal pointer, through up to four constant steps (`e == a + 1; q == e + 1`). This only selects: coverage, provenance and quantity are checked as before.
- The equality graph restates a place at a constant distance from a held one: `d + 3` over `a` when `d == a + 1`.
- A store and a read written from names a constant distance apart are compared by that distance, so a store to `d[2]` changes `a[3]` and leaves `a[2]`.
- A piece with one constant edge, `a[3..n]`, is selected by that edge when the facts show that its other edge reaches past the access.
- Forming a pointer first asks for the range an access there would use, and surveys the ranges in the block only when that finds none. When constants place an index outside the one piece written over its pointer, that check decides.
- A contract may own `a[4..7]` and view `a[7..i]` when the facts leave the view no element. Master refuses that. Without this, finding pieces by any name would have refused it under a second name too.
- The exit check files the memory of the clauses returned so far once. Its pointer lookups would otherwise file it again for every clause.
- Two searches for the pointers a cell may hold passed over a store that begins at another address, even when its bytes overlap the cell. They now compare the bytes.
- A store now leaves cells that it is known to miss under another name, and two rules follow from that. A cell held under an equal name counts as written, as the record of a dropped cell already does. A read wider than the cell at its start names its own value and owes that its bytes are written, instead of failing on the cell's type.
- A pointer with a 64-bit index is not restated over a held range with 32-bit bounds.

Design check
- Part: memory index, equality graph, pointer formation and contract entry (fast).
- Why this part: every call and every access selects its piece here, with no proof text.
- Fast: a piece is filed under the class of its base, and of that base without its constant steps, and is queried the same way. Each step is one lookup of the one sum its class retains, four at most, and none when no pointer is stated as a sum. `pieces_of_an_array_are_found_through_displaced_equal_names_without_scans` (4 to 256 pieces, names, and both), `pieces_with_one_constant_edge_are_found_without_scans`, `a_constant_step_is_restated_without_alias_scans` and `a_chain_of_constant_steps_is_followed_a_fixed_way` (16 to 1,024 names or links).
- Known limit: when no held range contains a formed pointer, the older survey of the block's ranges still runs.
- Fact-stable: the new lookups only select a held piece, whose use is then checked. The audit has 0 failing of 1,053,890 lowerings, as on master, and raise-lower the same 29 failures as master.
- Failure: the existing "missing resource fact", "overlaps its own `owns` clause" and "pointer arithmetic left the pointed-to object" messages.

## Effect

Compared with master 58c23e2643:

- 7,000 random programs with a known answer: correct ones that verify go from 1,187 to 2,450, none lost, no false one accepted (4,030 false).
- 3,427 programs that use one array through several names: correct ones that verify go from 705 to 1,352, none lost, no false one accepted.
- 2,840 programs that mix written and unwritten bytes under several names: correct ones that verify go from 308 to 554, none lost, no false one accepted.
- All 10,528 proof files in the repository: no verdict changes apart from this pull request's own tests.

One kind of contract that master accepts is now refused: an owned range and a view under another name that overlap for some or all of the values the contract allows, such as `e == a - 1; q == e + 1; n <= 3; owns q[1..4]; views a[1..n]`. No caller can meet it with `n > 1`, because the view would then be of memory the function owns. Master refuses it under one name, and under two when the ranges and the facts are simple enough. The way round is to state what holds, here `requires n <= 1`, which verifies.

Still refused, as on master, each with a way round in the contract or the proof that verifies:

- two pieces held under both names when only `a == e - 2` states the step: write `e == a + 2`;
- a symbolic step under the other name, such as `e - k` with `k == 1`: add `requires e - k == a + 1`;
- a range joined from two pieces with a symbolic cut, held under different names two steps apart: name both pieces from one array;
- a read at the last element of `a[4..i]` through a name one step away: name the range by the pointer that the program reads;
- a read of `d[2]` just after a store to `a[1]` into unwritten memory, when `a == d + 1`: add `have d + 2 == a + 1;` after the store.

## Tests

- New mdtests: calls through two names, a cell taken through an equal pointer at an offset, places two steps away, and a view of no element. Each has a counterpart that must fail: a cell past the end, before a symbolic cut, kept by a call, or changed by a store under the other name, and a view of an owned element.
- A must-fail test for the pointer stored across part of a cell. Master accepts it.
- Two bytes stored through two parameters are read whole, which master refuses, and a false claim about the value read.
- Four scaling tests, listed above.
- **One existing test changes**, the nightly `interior_base_alias_frames_only_distinct_objects_and_is_indexed`. It said that `base` and `alias + 1` byte, with `alias == base`, are not known to be different addresses. They are different, and Click now sees that, as it already did for two offsets on one name. The test now expects this and pins what matters: 4-byte accesses one, two or three bytes apart overlap, and neither is kept across a store to the other. Every caller that keeps a value across a store compares the bytes separately.

Checks run: `scripts/check.sh` (11,569 tests and the proof files) passed on the merge with master ceef78829a. The 194 proof files under `design/`, run on the merge with master 321f793bac, give the same result as master (166 verify, the same 28 do not). Clippy on all targets was run on the head of this branch. The programs, proof files and both audits were run on the commit before the first merge, against master 58c23e2643; two other sessions ran a further 27,600 programs on `c7e3b92090`, with none lost and no false one accepted. Of the nightly suite, 687 tests picked for the changed code were run; all pass. The import suites were not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
