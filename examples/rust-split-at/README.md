# Shared Rust slice splitting

`split.rs` uses the standard `split_at` method on unchanged shared byte-slice
functions. The sidecar proves the lengths of both results and the original
byte values read through each result, for variable split points. The split
copies metadata only; reads retain the original input's byte views.

The split calls the library's `slice::split_at<u8>`, whose contract requires
`mid <= bytes.len()` and returns the pair `(bytes[..mid], bytes[mid..])`; the
call is reported as a `Rust core` assumption. Lengths remain 64-bit. Endpoint
and empty splits are legal; an indexed read still requires a nonempty result.

This example destructures the pair into two plain bindings from a local
`&[u8]`; a retained pair is a tuple value (`design/charon-trial/split-slices/copies.rs`).
Discarded tuple elements, direct array receivers and mutable receivers
remain outside this example; `split_at_mut` is checked in
`design/charon-trial/split-slices/mutable.rs`. It does not verify the pinned
checksum libraries.

Build the pinned Charon with `scripts/build-charon.sh --install-toolchain`, then run:

```sh
cargo run --bin click -- import lock examples/rust-split-at/split.click
cargo run --bin click -- verify examples/rust-split-at/split.click
cargo run --bin click -- profile examples/rust-split-at/split.click
cargo run --bin click -- audit examples/rust-split-at/split.click
```
