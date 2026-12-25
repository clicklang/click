# Facts about a vector in a struct's field do not read back

Not a soundness hole. Master 7cd2653e01, `click audit raise-lower`.

Click writes a field of a named local struct back as a field read with no
`field_type` (`surface_synthesis.rs`). `enum_program_value_type` in
`src/surface/lowering/annotations/elaborator.rs` looked only at `field_type`, so
it refused `log.entries` as an algebraic value: "internal error: elaboration
could not type this algebraic term". The read's `lowered` load has the type.

- `fix.patch`: use that type (11 source lines), a fixture and a nightly test.
  On the fixture master fails 9 of 37 facts, the fix none.
- `count/`: the first program found. `cx.py BIN`: the shapes tried.

No user-visible effect found: the same facts written by hand are accepted, and
verification and the expansion audit pass.

Together with the row 356 patch: `struct-vectors` goes from 8 failing facts to 0,
and the gate passes (11,125 tests).

Left (`vec2nd` in `cx.py`): a range over a local struct's vector field (24 bytes
at offset 0) is written back as the whole struct, `(&l)[0..1]` (32 bytes).
