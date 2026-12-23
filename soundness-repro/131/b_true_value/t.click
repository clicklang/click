verifying "lib.rs";
contract fn Adds(y: i32) -> i32 { let a: i32; requires -100 <= y and y <= 100; ensures result == y + a; }
fn u::ap(f: &dyn Fn(i32) -> i32, x: i32) -> i32 { requires Adds(f, { a: 5 }); requires x == 10; ensures result == 15; }
fn u::c2.statement(1).initializer(y: i32) -> i32 { requires -100 <= y and y <= 100; requires 0 <= k and k <= 100; ensures result == y + k; }
fn u::c2() -> i32 { ensures result == 15; }
