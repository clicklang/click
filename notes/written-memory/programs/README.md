# Test programs for the written-bytes rule

Attack programs and their correct counterparts, one per directory. Run one with
`click verify <directory>/<name>.click`. `verdicts.tsv` records what debug builds
of master f2cd06594b, this lane's branch, and its trial merge with #7710 answered on
2026-12-25. The merge build has the `&next` fix described in `../README.md`.

`bad` in a name means the program must be refused, `ok` that it is correct.
Other names say what the program does.

Known answers that differ from the name:

- `l26/ok_late` is correct and refused by design: it folds before it writes, under a
  plain `owns`.
- `ho/ok_bl`, `ho/ok_ex`, `ho/ok_ex2`, `ho/ok_loc`, `hz/ok_plain` are correct and
  refused on all three.
- `hz/bad_ownret`, `hz/bad_ownthrow` verify by design. `hz/bad_throwmalloc` verifies
  and is harmless.

`fv` and `fv2` are closed programs that prove `result == 1` on master. Compiled with
clang 18 at -O1 or -O2, `fv` returns 0; `fv2` was not compiled.

`hid` covers hidden pointers. The merge refuses the ones with `unwritten`, `uninit`,
`trashed` or `other_written` in the name, and `inst2` and `nest`, as it must; it
verifies the rest. Master refuses many of the `hid` programs only because it has no
`uninitialized(...)` in resource bodies.

`guard` shows an **open hole in this branch** (0538cdc431). A guarded body that holds
`uninitialized(...)` is marked only where its guard is already known, at entry or when
a call returns it. If a later `if` in the C code settles the guard, the bytes were never
marked and a read is accepted. `box_u`, `auto`, `call`, `nested` and `closed` must be
refused and verify here. `closed` proves `result == 1`; clang 18 gives 0 at -O1 and -O2.
The cause is `folded_unwritten_ranges` in `call_initialization.rs`: the expansion of a
body whose guard is undecided is `None`, and that counts as no unwritten bytes.
