# Row 319: taken memory returned unwritten by a later call

Base 5b6d86614d against fix cad1e82419. `t.py` holds 301 programs (`F_` must be
refused, `T_` is correct); `S=dir python3 t.py base,new [regex]` runs them.
`results.txt` gives base, then fix. `mu/gen.py` uses the modelled pthread mutex.
`n.c` is a runnable implementation of `F_m8`; clang returns an unwritten value.

- `F_`: 77 newly refused, 39 refused by both, 16 still accepted.
- `T_`: 113 accepted by both, 10 newly refused, 46 refused by both (many are
  proof scripts with the wrong number of steps, or lines Click never accepted).

Still accepted: `F_ww*`, `F_m*`. Written memory comes back under a new pointer
`q`; `lose(q)`, or `take(q); putu(q)`, leaves it unwritten; `same(q, &x)`.
Newly refused: `T_qa`, `T_r5`, `T_v3`, `T_wb5` (named resource given back by a
call), `T_arr5`, `T_wg`, `T_wi` (array cells given back one at a time), and
`T_ow3`, `T_ow4`, `T_k4` (written memory returned under another pointer).
