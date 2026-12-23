pub fn go(f: fn(i32) -> i32, x: i32) -> i32 { f(x) }
pub fn run(x: i32) -> i32 { go(run, x) }
