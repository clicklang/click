# Lane 7's exit repair: false separations at a function's exit

Attack on d745653983 (`separate(X, memory(cell))` at an exit, when the function holds a range
covering the cell), compared with 78b56884ce, which it is built on.

- `by-hand/`: `F_*` states a false separation, `T_*` a true one, and `B_*` is the same program with
  `ensures 0 == 0`, which must verify or the refusals mean nothing.
- `generate.py SEED COUNT DIR` writes random programs with the same three kinds. It decides
  false or true by enumerating small layouts. Seeds 2 and 3 were run with a count of 500; only
  claims whose `B_*` program verifies were counted.

| Set | Before | After |
|---|---|---|
| Generated, false accepted, of 1,743 | not run | 0 |
| Generated, true accepted, of 2,925 | 357 | 891 |
| By hand, false accepted, of 125 | 0 | 0 |
| By hand, true accepted, of 72 | 19 | 64 |

`internal-error/` holds an unrelated program: a loop inside a `with` stops with an internal error on
both builds, and on master d5098900f2.
