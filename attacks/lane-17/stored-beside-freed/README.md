# Stored cells read after a call that frees a block

`generate.py` writes 544 small programs into `a/`: a cell is read before and after a call that frees `x`. They
vary where the cell is, which cells the callee writes and under what name, and what the cell holds.
`F_` must be refused, `T_` is correct, `U_` holds an unknown pointer that may be the freed one.
On master d5098900f2 no `F_` verifies, and 48 of 97 `T_` do.
