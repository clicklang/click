# Test programs for the written-bytes rule

Attack programs and their correct counterparts, one per directory. Run one with
`click verify <directory>/<name>.click`. `verdicts.tsv` records what debug builds
of master f2cd06594b, this lane's branch at 5eded74e99, and the trial merge in
`../README.md` answered on 2026-12-25.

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

`guard` and `late` hold unwritten bytes under a guard, case or bound that is settled
after entry: by a C `if`, an early return, a loop condition, a callee's `ensures`, or a
match on a list. Until 0538cdc431 the branch marked such bytes only where the guard was
known at entry or when a call returned the resource, so `guard/closed` proved
`result == 1`; clang 18 gives 0 at -O1 and -O2. Fixed in 3871d01981: bytes that an
`uninitialized(...)` clause supplies need evidence of a write wherever they are read,
lent, folded or returned, and a resource that cannot be opened counts as unwritten.

`late` is mostly pairs that differ only by the word `uninitialized`: 69 programs to
refuse and 78 correct ones. Master refuses all 69 only because its resource bodies do
not have the word. Correct programs that failed on their own proof script or an
unrelated limit were left out with their bad twins; none was refused for unwritten bytes.
C++ is covered by the mdtests `cpp_a_test_does_not_make_a_guarded_resource_written.md` and
`cpp_a_guarded_box_of_written_bytes_is_read_through_a_reference.md`. Rust is not covered:
its front end is not installed here.

`l27` holds lane 27's programs and others written from them; `verdicts-l27.tsv` has
their verdicts at c46056026d. `bad_A*` turn a guarded `uninitialized(...)` clause into
the written one. They verified up to 5eded74e99, because one comparison of two such
clauses left the word out. The rest cover lengths that are not `int`, `memset`,
`memcpy`, and array fields.

Correct ones still refused: `ok_B2_8`, `ok_B2_arr` and `ok_B2_sizeof` (after `memset`,
the proof must first state that every byte is `defined`, as `ok_forall` does), and
`ok_B2_cpy` and `ok_forall_cpy` (`memcpy` into memory that is not a local).
