Lane 7's run on master c93806a2 (Rust tools needed; not rerun by the coordinator).

```rust
pub fn t(p: &Option<u8>) -> i32 { 1 }
```
```click
fn u::t(p: &Option<u8>) -> i32 { views *p; ensures address(p + 1) == address(p) + 8u64; }
```
Verifies; `size_of::<Option<u8>>()` is 2. Same for `&Vec<u8>` (24), and for
`ensures viewable((p as (uint8 *))[0..8])`.
