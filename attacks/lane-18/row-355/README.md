# Row 355: a trait instance's promises and generic implementations

Programs against 5fe458ced4 of `claude/soundness-11-termination-and-induction`.
`python3 b.py BIN [NAME...]` captures and verifies each program with the `click`
binary `BIN` in `lib.py`'s directory `S`: `_F` is false and must be refused, `_T`
is its correct twin.

- `a.py`: argument types, repeated parameters, default methods.
- `b.py`, `f.py`: declaration order, missing blocks, `requires`, two instances.
- `c.py`: 21 correct and 18 false promises for `x -> x`; `e.py` states the
  correct ones for a concrete implementation.
- `d3.py`: promises about an object's state.
- `g.py`, `i.py`, `j.py`, `l.py`: blocks and implementations in several modules,
  equal method names, swapped parameter names, fixed arguments.

No false promise a caller can use is accepted. `unus_F` in `f.py` and `a.click`
in `i.py` are accepted: that capture never names the instance, and each module
that names it refuses the promise.
