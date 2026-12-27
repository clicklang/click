# Correct loops that work on a moving piece

`loops.py DIR` writes 598 correct loops over `uint8` and `int32` arrays. Each body lends, copies,
sets or stores one to three elements at `p + i`, `p + n`, `p + 1` and similar places, alone or inside
an `if`, a nested loop, a folded resource, a `with` or a struct that holds the pointer.
`cmp.py DIR FIRST OTHER...` lists the programs `FIRST` verifies and another binary refuses.

| Version | Verified | Lost against master |
|---|---|---|
| master `d5098900f2` | 498 | |
| rows 408 and 409, `cc75516239` | 498 | 0 |
| a block stored beside a freed one, `4bcd7e0a38` | 498 | 0 |
| equal pointer, `24e495bdef` | 498 | 0 |
| a new block without a name (row 403), `5df53b70b4` | 498 | 0 |
| six rows, `283a196283` | 498 | 0 |
| rows 377, 380, 381 and stored block, `328ded0686` | 498 | 0 |
| written memory, `4a6f937b47` | 116 | 386 |

`pointers.py DIR` writes 56 correct loops that read or compare pointers during or after the loop.
Master verifies 34 of them, and no version in the table loses one.

`all.py` runs every saved program in `attacks/lane-17` and compares the verdicts; `why.py` groups the
losses by message.
