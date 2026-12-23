# Soundness fuzzers

Not part of the build. Each script writes random C with a `.click` file, runs
`click verify`, and prints `HIT` when a claim is accepted that its simulation
of the program refutes. They never compile or run the generated C.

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
