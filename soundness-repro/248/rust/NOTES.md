Row 248 in safe Rust (lane 24's run, 3b01adf8; not rerun by the coordinator). `t` returns 5; Click proves 7.

```rust
pub struct Bx<'a> { p: &'a mut i32, v: i32 }
pub fn s7(a: &mut i32) { *a = 7; }
pub fn s5(a: &mut i32) { *a = 5; }
pub fn t() -> i32 { let mut x = 2; { let mut d = Box::new(Bx { p: &mut x, v: 0 }); s7(d.p); s5(d.p); } x }
```
```click
fn CR::s7(a: &mut i32) { owns *a; ensures *a == 7; }
fn CR::s5(a: &mut i32) { owns *a; ensures *a == 5; }
fn CR::t() -> i32 { ensures result == 7; }
```
