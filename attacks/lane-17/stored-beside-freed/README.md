# Stored cells read after a call that frees a block

`generate.py` writes 544 small programs into `a/`: a cell is read before and after a call that frees `x`. They
vary where the cell is, which cells the callee writes and under what name, and what the cell holds.
`F_` must be refused, `T_` is correct, `U_` holds an unknown pointer that may be the freed one.
On master d5098900f2 no `F_` verifies, and 48 of 97 `T_` do.

`generate-blocks.py SEED COUNT DIR` makes random sequences of calls that free, move and store blocks named
through cells (`block(a[0])`), and works out in every world whether each call is given a block that is held.
`hand/` adds loops, new blocks at a freed address, partial ranges and cells inside the freed block. In both, an
argument of an `owns` clause is read at the call's entry, so `owns block(o[0])` gives back the old block.
