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
- `scope_ends_in_loops.py`: `scope_ends.py` inside a loop proved with `loop`;
  it proves true claims, so use it instead of `LOOPS=1`.
- `nested_proved_loops.py`: two nested loops, both proved with `loop`, that
  write a variable directly, in an inlined function or through a pointer.
- `nested_for_transfers.py`: `nested_transfers.py` with `for` loops whose step
  writes the claimed variable (row 254).
- `heap_loops.py`: a loop that reads, writes and frees one `malloc` block. An
  accepted copy of a freed pointer (`q = p`) is not reported.
- `array_loops.py`: `forall` invariants over an array. NOT USEFUL YET: it
  verified 0 of 34 true claims, so its refusals say nothing. It found a crash.
- `hand_attacks/`: `python3 run.py CLICK aN.py`, written by hand. Labels
  starting `F` are false claims and `T` true ones; `<<<<<` marks a false claim
  accepted or a true claim refused. Run it in an empty folder: it writes files.
