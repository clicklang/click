# Shared byte split_at checkpoint

`split.rs` and `split.click` are byte-identical copies of the original
`examples/rust-split-at` source and frozen sidecar. All four claims verify
through genuine, pinned Charon ULLBC: left/right lengths and left/right byte
reads. `empty.click` and `endpoints.click` check empty and endpoint results.
Integration tests also check full-width lengths, invalid midpoints, and empty
reads.

`copies.rs` retains a split tuple, copies it, replaces a tuple with another
split, and exercises source names that collide with component storage names.
Its three contracts verify without compiler-local observations.

The adapter recognizes the resolved shared `core::slice::split_at` method
and calls the library's `slice::split_at<u8>`, whose contract returns the
pair of halves as one tuple value (`design/tuples.md`, step T3): a retained
pair is a tuple local, copied and reassigned whole, and `pair.0`/`pair.1`
are its fields; a pair destructured at once reads both fields of the call's
result. Borrowed tuples and splits of slices of other than integers remain
unsupported.

`widths.rs` splits slices of other integer elements: a `&[u32]` with
`split_at`, a call of the library's `slice::split_at<u32>`, and a
`&mut [i64]` with `split_at_mut`, a call of `slice::split_at_mut<i64>`.
Its contracts read both halves' lengths and elements, destructured and
retained, write through mutable halves directly and through a retained
half, lend each half to a callee, and return each pair whole. The halves
are slices of the receiver's element, read in place as a byte pair's are.

`retained.rs` keeps the pair, `let pair = bytes.split_at(mid)` or
`split_at_mut`, and reads `pair.0.len()`, `pair.1.len()` and an element of
each half, shared and mutable, and writes `pair.1[0]`.
`lend_retained_right` lends `pair.1` to `set_first` and returns
`pair.0[0]`, the receiver's first byte at entry, with no written proof.
rustc copies a
component into an unnamed temporary to dereference it; the importer reads
that temporary as the component place (`bind_component_places`).

`mutable.rs` splits a `&mut [u8]` with `split_at_mut`, a call of the
library's `slice::split_at_mut<u8>`, whose contract names no resource: the
caller's `owns *bytes` covers writes through both halves. `write_halves`
writes through each half directly; `lend_halves` passes each half to
`set_first`, whose contract `owns *x`, lending it that sub-range, and
`bytes[0]` keeps its value across the second call with no written proof;
`lend_right_read_left` lends only the right half and returns `left[0]`,
the entry byte; `halves` returns the pair.

To refresh and verify from the repository root, with the pinned tools active:

```sh
target/debug/click capture design/charon-trial/split-slices/split.click
target/debug/click verify design/charon-trial/split-slices/split.click
target/debug/click capture design/charon-trial/split-slices/copies.click
target/debug/click verify design/charon-trial/split-slices/copies.click
target/debug/click capture design/charon-trial/split-slices/mutable.click
target/debug/click verify design/charon-trial/split-slices/mutable.click
target/debug/click capture design/charon-trial/split-slices/retained.click
target/debug/click verify design/charon-trial/split-slices/retained.click
```

The empty/endpoint configs share the original split extraction; refresh their
lock identities together when refreshing that artifact. Ordinary tests check
frozen source/proof parity, boundaries, forged declarations/projections,
missing authority, false claims, tool agreement, expansion, and deterministic
work at lengths 8/128/1024. The live gate re-extracts the five sources and
checks transactional rejection of splits of slices of other than integers.
