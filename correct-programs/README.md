# Correct programs for comparing two builds

These programs are correct C with correct claims. A build that newly refuses one has
lost a correct program. Not every one verifies today: a build may miss a proof. Compare
two builds; do not read a refusal alone as a regression. This branch is an archive, not
meant for `master`.

    for f in sets/*.tar.gz; do tar xzf $f; done
    RUST_MIN_STACK=8388608 python3 compare.py OLD/click NEW/click lw rj-r r539-p

`LOST` is accepted by the first build only, `GAIN` by the second only. The whole archive
takes hours with debug builds; `rj-r` is slowest, since many of its proofs use up the search budget.

| Set | Programs | What they cover |
|---|---|---|
| lw | 1001 | loops that lose and rewrite bytes, under equal pointers and split ranges |
| f319-lp | 840 | everyday loops that lend an owned struct to calls |
| rj-r | 900 | random: cells lost, filled, stored, copied, taken and given under three names |
| rj-q | 29 | memcpy, memset or assignment over a struct or array a call left partly unwritten |
| r19-p, r19-v | 500, 400 | random: ranges split and joined by calls |
| r473-p | 400 | steps to an address before or after a held cell of the same object |
| r539-p, r539-j | 500, 300 | boxes whose block one arm or call replaces, then freed |
| f771-r | 582 | boxes with hidden pointers passed through calls that keep or exchange the block |
| n91-p ... n91-u | 355 | values copied by memcpy, memmove or a user's function, shown with the `click::bytes` laws |

`generators/` makes some of these sets again, and wrong programs beside them (names ending
in `_F`, or `false` in the output). Master 7a78282a13 refuses all of the wrong ones it was
run on except `F_set5ret`, which is judged harmless: the pointer's value stays unknown.

## Results at 7a78282a13 (#8291) against ea4c65cd9f

29 of 39 sets finished; the 39 are 33 stored sets and 6 new sets for the copy laws. No wrong
program is newly accepted. Every program newly refused uses memcpy or memmove; #8291 asks for
proof lines there. Two kinds stay lost with those lines:

- `float` and `double` copied by memcpy, alone or as a member: no `decode` law covers them (`n91-s`, `n91-t`).
- A local that holds a value and is refilled by memcpy in a loop: "the loop body leaves the
  local uninitialized", though `defined` was proved in the body (`n91-s/loop_*_i_T.md`).

419bacf3fc (equal pointers in loop clauses) loses nothing more than 7a78282a13 in those 29
sets, and gains 67 correct programs: 19 in lw and 48 in rj-r.

Not finished: r539-p, r539-j, the f526, hidden-pointer, r330, l14, r425, or-chain, f771-r and
allocation (`hunt`) sets.

## Row 319

The repair is on `claude/soundness-21-forget-at-take-a46`. Open points: it predates #8291, which
rewrote `call_initialization.rs`; the full gate has not run on its last commit; the refusal test
for a loop that keeps a record of what it gave away before the loop was left out, because
master still accepts that program.
