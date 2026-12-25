# Six branches merged

Programs run on master 7cd2653e01 with these merged in this order: #7956
(bf2cb02553), #7710 (9a71784188), row 338 (e0f3f116eb), lane 5 (443d0b9f7a),
#7938 (8a8394872f) and row 328 (8c8726b0ee).

Each `gen_*.py` writes programs into the current folder, after deleting the
`.c` and `.click` (C++: `.md`) files there. Run them with
`../hidden-pointers/run.py`, or `click verify` on each file. Most programs
ending in `T` are correct. Exceptions: `df_lend_T3` in `gen_definedness.py` is
false. `df_mem_F` there, and `lp_I` in `gen_joins_and_loops.py`, are correct.

- `g_T` and `gen_taken_in_one_arm.py`: correct programs #7956 refuses, where one
  arm of a branch gives a global to a call.
- `gen_taken_globals.py`: a global taken inside a resource that hides its
  pointer (`hi_F`, `hs_F`) can still be read. The other shapes are caught.
- `gen_hidden_global_writes.py`: correct programs (`stat*`) that master
  7cd2653e01 verifies and #7710 merged onto it refuses. #7710's own base,
  562cab361a, refuses them too.
- `gen_hidden_and_filled.py`: hidden pointers into ranges a call filled.
  `foldpass_*` is the known acceptance of unwritten bytes in a folded resource
  (ledger rows 46 and 95).
- `gen_locks_and_threads.py`: the `mx_*`, `mg_*` and `tg_*` correct versions do
  not verify, on master either, so those groups show nothing.
- `gen_cpp_generic_values.py`: needs the C++ exporter, which refuses to lend a
  local of type `T`. Only `par_*` and `mess*_H` export.
- `rust/`: contracts for `borrow::mess` that leave part of a borrowed value
  unwritten. Copy one to `v.click` beside `borrow.rs`, with `CLICK_CHARON` set.

Written for the repaired #7956 (1620a0bcbc), run on it and on master 7cd2653e01:

- `gen_taken_joins_calls.py`: a taken global read after branches, loops, `match`,
  `with`, conditional contracts and callbacks. Master accepts most `_F`; the
  repaired head refuses them all. `condu_G` is a correct program.
- `gen_taken_mutex.py`, `gen_taken_threads.py`: the same through a mutex's
  protected state and a worker thread. Both builds refuse every false one.
