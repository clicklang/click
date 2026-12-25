# Resources that hide a pointer

Attacks on #7710 alone (head 9a71784188), and on the repair that follows it. The
repair was built on master 86e7443cde with
`attacks/lane-17/row-313/instance-moments.patch` (at 4c097b4d5d) and #7710.

Every program puts a resource around `x`, changes it to hold `y`, and then
claims the hidden pointer is still `x`, or that two resources hide one pointer.
The `gen_*.py` files write the programs into the current folder; `run.py` runs
them. Use an empty folder, because each generator first deletes its `.c` and
`.click` files.

- `gen_grid.py`: every container, way of changing it, and event (call, branch,
  loop) combined. `gen_grid_values.py` claims the old cell's value instead.
- `gen_targeted.py`: `with`, `branch ensuring` and named children.
- `gen_nested_events.py`: calls and branches inside a `with`. Its `e_*` and
  `k_*` programs show nothing: `r(0).q` proves no true claim either.
- `gen_join_clauses.py`, `gen_named_and_arguments.py`: clause orders in
  `ensuring`, named instances, and arguments read from memory.
- `c-visible/`: the C program itself reads the pointer and returns 7 where the
  false claim says 5. `nk_*` are controls: nothing changes, so both must verify.

A program whose `T` version does not verify says nothing about the verifier.
