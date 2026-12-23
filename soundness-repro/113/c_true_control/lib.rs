pub fn apply(f: fn(i32) -> i32, x: i32) -> i32 { f(x) }
pub fn k(x: i32) -> i32 { 3 }
pub fn g<T: Copy>(x: T) -> i32 { apply(k, 1) }
pub fn cb(x: i32) -> i32 { g(1u32) }
