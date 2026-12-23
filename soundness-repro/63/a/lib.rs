pub fn a<T: Copy>(x: T, n: i32) -> i32 { a::<u32>(0, n) }
pub fn run(n: i32) -> i32 { a::<u32>(0, n) }
