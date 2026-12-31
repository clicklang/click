# Keep an object beside a freed block usable

Since #8302 a freed block's names are followed back past a store. With `fact o->r + 1 == o->p` the block is then also known as `o->r + 1`, and the freed check compared only the base of the address. The object at `o->r`, beside the block, was treated as freed too, and 66 correct programs of a test set were lost.

A pointer on the same base is now placed in the block by its distance from the block's start:

- outside the block, it is not freed;
- inside, it is freed;
- at the block's start or end, it is freed unless something held shows a live object there.

60 of the 66 verify again. The other 6 keep the neighbour in a folded resource across the store; unfolding it before the store makes them verify.

```text
Design check
- Part: the freed-block check when a pointer is used (fast)
- Why this part: every use of a pointer owes it, and it already ran there
- Fast: reads the freed blocks recorded for the pointer's base, keyed by that base. For a caller's pointer only the first block reached is asked, as before. Scaling tests: `a_pointer_beside_a_freed_block_is_placed_without_visiting_others` and the existing `a_freed_block_is_found_beside_any_number_of_displaced_pointers`
- Slow: nothing added
- Fact-stable: facts only decide whether the use is refused; the term does not change
- Failure: the existing "use of a pointer into a freed allocation"
```

**Programs accepted that #8302 refused.** In a grid around the lost programs, 180 are neither plainly right nor plainly wrong: the pointer may be the end of one object and the start of the freed block. They are right to accept where something held shows a live object at that address, because C lets a program use a pointer to a live object, or one past its end, whatever was freed beside it. A search for a pair of these programs that proves a false statement found none.

**Still refused or still accepted, named in `undefined-behavior.md`:**

- A pointer to the end of a live object is refused where the freed block starts at that address, unless the C forms it from the pointer the object is held under: 48 programs of the grid, 36 of which #8301 accepted. There is no way round it in the proof.
- A distance that is not a constant (`fact o->p + o->k == o->r`) gives the block no other name, so such a pointer is still accepted after the free, as on `master`.
- The same goes for a pointer known only through a second fact (`fact o->t == o->r` beside `fact o->p + 1 == o->r`). 20 false claims were tried against the first of these two gaps and 13 against the second; none verified.

**Checked.**

- `scripts/check.sh` passes on an earlier `master` (11,704 + 5 tests); Clippy is clean.
- Raise-lower, fact-stability and expansion audits on an earlier commit: no new failure from this change.
- Generated programs: 648 wrong ones around constant distances are refused; none of 3,802 correct ones is lost; no wrong program is newly accepted in these sets. A separate set of 4,271 programs newly accepts 8 wrong ones. `master` accepts the same program without the distance fact; it refused these 8 only because it took the neighbour for part of the block.
- 688 `design/` and `examples/` files give the same result as an earlier `master`.

**Not run.** The nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
