pub fn go<T: Copy>(t: T, f: fn(i32) -> i32, x: i32) -> i32 { f(x) }
pub fn three(x: i32) -> i32 { 3 }
pub fn run(x: i32) -> i32 { go(x, three, x) }
