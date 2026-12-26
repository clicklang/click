# Enum byte claims: attack sets

Working files for the enum-byte repair, kept so they are not lost. Drop this
directory before any pull request.

Each block is `@name`, a Rust file, `---`, helper contracts, `===`, then one
claim about `f` per line, marked `T` (true) or `F` (false). `r3.py` runs them;
its paths are those of the machine it was written on. `a.rs` and `b.rs` list
the bytes each enum value leaves unwritten.

These labels are wrong:

- `def_o64`, `o64_new`, `o64_ret`, `o64_mv`, `o64_asg`: `F`, but true.
- `rsok_*`: `T`, but false.
- `bytes_to_typed`, second claim: `F`, but true.
