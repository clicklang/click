verifying "lib.rs";
fn shapes::b<T: Copy>(x: T, n: i32) -> i32 { ensures result == 7; }
fn shapes::a<T: Copy>(x: T, n: i32) -> i32 { ensures result == 7; }
fn shapes::run(n: i32) -> i32 { ensures result == 7; }
