verifying "lib.rs";
contract fn U(x: i32) -> i32 { ensures result == 3; }
fn x::go<T: Copy>(t: T, f: fn(i32) -> i32, x: i32) -> i32 { requires U(f); ensures result == 3; }
fn x::three(x: i32) -> i32 { ensures result == 3; }
fn x::run(x: i32) -> i32 { ensures result == 3; }
