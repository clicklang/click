pub fn apply(f: fn(i32) -> i32, x: i32) -> i32 { f(x) }
pub fn cb(x: i32) -> i32 { apply(cb, 1) }
