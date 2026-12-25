# Lane 18 attack programs

`row-346/`: `with(...)` on a resource without fields keeps a separation made
before the block. `run.click` proves that `run` returns 4; it returns 9.
`control.click` is the same file without the false claims. The `u_*_F` files are
other shapes, each with a true twin `u_*_T`. `cpp_u.md` is a C++ one. All
verify on master f9b0b5d7d7, with and without the row 313 patch. The cause: `with`
leaves the folded resource in the state while its body is open
(`folded_resources` for `ResourceBodyAccess::Open` in
`src/surface/proof/resources.rs`), so `HeldSince` in
`src/kernel/primitives/held_since.rs` counts it as held folded across the write.

`row-313/refused/`: false claims (`_F`) and twins without the claim (`_T`), all
refused by the row 313 patch.

`row-313/newly-refused/`: correct programs that master f9b0b5d7d7 verifies and the
row 313 patch refuses.

`row-313/lists/`, `row-313/threads/` and `row-313/rust/` hold recursive lists,
mutex and create/join programs, and Rust programs, named the same way. For
Rust, rename a `.click` file to `v.click` beside `v.rs` and run `click capture`
first. `row-346/rust_with/` is row 346 in Rust.
