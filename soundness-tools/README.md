# Scratch generators from soundness lane 12

Not meant to be merged. Each takes `CLICK SEED COUNT`; `B2=OTHER_CLICK` tries
accepted false claims on a second build, `J` sets the threads, `OUT` the output
folder. A line starting `BAD` is an accepted false claim.

- `loop_generator.py`: one loop over scalars, arrays, structs and pointers.
  Compiles its own C with gcc. `GT=1` leaves each loop by `goto`.
- `pointer_written_locals.py`: locals written through pointers that only a
  call's contract or a loaded cell identifies (ledger rows 233, 225, 248).
  Compiles its own C with gcc.
- `scope_ends.py`: every way a block can end, then a read through a pointer into
  it (row 251). Truth from an interpreter that tracks lifetimes. `LOOPS=1`
  proves almost no true claim, so its refusals say nothing.
- `random_scopes.py`: the same with free-form programs; it did not find row 251.
- `nested_transfers.py`: undecided `break`, `continue` and `return` in an inner
  loop or `switch`, automatic and with written `maintain` scripts (row 254).
