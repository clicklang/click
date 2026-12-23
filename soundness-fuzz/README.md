# Soundness fuzzers

Not part of the build. Each script writes random C with a `.click` file, runs
`click verify`, and prints `HIT` when a claim is accepted that its simulation
of the program refutes. Only `statements.py` compiles and runs what it wrote,
with gcc and its sanitizers, outside Click.

    python3 SCRIPT PATH_TO_CLICK SEED SECONDS

- `calls.py`: a caller and one callee it generates. The caller is judged
  against any behaviour the callee's contract allows.
- `operations.py`: a caller made of random operations on memory: allocate,
  produce, consume, give back, copy, reallocate, return a pointer or a struct,
  box a pointer, call through a function pointer, loop, index arrays, fill a
  range, branch, compute with integers. Each hit is shrunk, and
  its remaining operations are its signature. `NO=take,box` turns operations
  off, `AR=1` always adds arrays, `LONG=1` makes longer programs, `W=mk:6,touch:4` sets weights, `UP=1` adds struct parameters with a union.
- `contracts.py`: one function over nested structs, arrays and unions, with
  partial `owns` and `views` clauses.

`operations.py` found known holes 178 and 177 from random programs. An earlier
version of it also found 188 and 194, with weights raised for them.
- `resources.py`: one to three layers of declared resources over one cell, each
  `owns` or `views`, moved by helper functions with real bodies. Helpers are
  verified alone first; callers are built from the accepted ones. It found known
  hole 182. `HIDE=1` drops helpers of that shape, `G=0` drops guards.
- `loops.py`: a loop with random written invariants, measures and claims, judged
  by running it on many inputs. `NEST`, `CALLS` and `HOLD` (0 to 1) set how often
  there is an inner loop, a contract or inlined call in the body, and a struct
  field holding a local's address. It found known hole 233.
- `statements.py`: random C statements (all integer types, `switch`, `goto`,
  loops, early return, inlined helpers), 400 random inputs each. It also reports
  a program with undefined behavior that verifies.
- `local_aliases.py CLICK`: not random. Every way to learn that a pointer is `&x`
  times every way to write through it twice. On master 1b441d63 many rows are
  `HIT` (known hole 248 and its family).

`operations.py` counts `value proved`: programs whose exact result is proved.
Only their refused false claims show that something was tested. `#203` and
`#147` count hits it recognizes as those known holes.
- `counted_members.py`: helpers that create and destroy members of a counted
  resource, and callers of them.
- `integer_edges.py`: mixed integer widths, bit-fields, enums and `_Bool` with
  parameters near the limits of their types. gcc and clang judge it with the
  undefined-behaviour sanitizer.
- `pointer_routes.py CLICK [CLICK...]` and `pointer_routes_more.py`: fixed
  tables, not random. A local's address goes through an object, a resource or a
  global, 5 is written through it, and the old values must be refused. A row
  shows the exit codes for 5, 2, 7 and 0.
- `compare_builds.py`: pass it as the CLICK argument, with `NEW` and `OLD` set
  to the absolute paths of two builds and `DIFF` to a directory. It answers as
  `NEW` and saves each input on which the builds differ.
- `produced_memory.py CLICK [CLICK...]`: a fixed table for known hole 178. One
  call consumes a cell and promises its value, another produces it again, and
  the promised value must be refused.
