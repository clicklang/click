verifying "lib.rs";
contract fn C(x: i32) -> i32 { ensures 1 == 0; }
fn m::apply(f: fn(i32) -> i32, x: i32) -> i32 { requires C(f); ensures 1 == 0; }
fn m::g<T: Copy>(x: T) -> i32 { ensures 1 == 0; }
fn m::cb(x: i32) -> i32 { ensures 1 == 0; }
