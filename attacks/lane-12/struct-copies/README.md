# Struct copies at random indexes

`gen_struct_index.py` writes programs into `p/` that copy a struct through a
random index expression, and `truth.c`. `gen_int_pointer.py` does the same for
`px/` and `truthx.c`, copying through an `int` pointer.

Build the truth program with `gcc -w -fwrapv -O0`. It evaluates each index for
every allowed input and prints the lowest and highest byte offset. The copy is
in bounds exactly when both lie in 0 to 24. `judge.py VERDICTS TRUTH` compares
these with the output of `../lost-separations/generators/run.py`.
