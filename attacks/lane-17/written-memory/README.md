# Attacks on the written-memory rule

Programs against lane 13's candidate `4a6f937b47` (rows 46 and 95), compared with master
`d5098900f2`. File names start with `F` (wrong, must be refused), `T` or `V` (correct) or `U`
(reads a written byte that a resource holds as `uninitialized`; either verdict is sound).

| Set | Wrong programs | Accepted |
|---|---|---|
| `gen.py 1 300`: random calls, folds, `if`, loops, `with`, `memset`, `memcpy` | 135 | 0 |
| `gen2.py 5 250` and `gen2.py 6 700`: a correct program plus one last use of an unwritten byte | 1,837 | 0 |
| `unions-padding-lengths.py` | 74 | 0 |
| `callee-keeps-written.py`: a callee that borrows `uninitialized` memory and leaves it less written | 35 | 0 |
| `caller-forgets.py`: a caller that reads after lending a resource over `uninitialized` memory | 33 | 0 |

In `gen2.py`'s sets, 967 of the wrong programs extend a correct program that verifies, so the last
use is the only reason to refuse them. Seven more files do not parse and are not counted.

`lost.py` compares the correct random programs that both versions parse: 676, of which master
verifies 150 and the candidate 385. The candidate refuses 2 that master verifies.

## `refused-loops/`: correct loops the candidate refuses

`the loop body leaves memory uninitialized that a clause held as initialized at the loop head`

| Program | Loop body | Master | Candidate |
|---|---|---|---|
| `b_two` | `memcpy(p + i, q + i, 2)` | verifies | refused |
| `k_memset` | `memset(p + i, 0, 2)` | verifies | refused |
| `A_n` | a helper that owns two bytes at `p + n` | verifies | refused |
| `X_gapset` | `memset(p + 4, 0, 2)`, with `p[3]` unwritten before the loop | verifies | refused |
| `A_one_call` | a helper that owns one byte at `p + i` | verifies | verifies |
| `m_store` | `p[i] = q[i]; p[i + 1] = q[i + 1]` | verifies | verifies |
| `W_foldin`, `W_with`, `X_gapw` | the same bodies, with the range folded and unfolded | verifies | verifies |
