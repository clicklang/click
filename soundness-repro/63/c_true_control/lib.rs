pub fn b<T: Copy>(x: T, n: i32) -> i32 { 7 }
pub fn a<T: Copy>(x: T, n: i32) -> i32 { b::<u32>(0, n) }
pub fn run(n: i32) -> i32 { a::<u32>(0, n) }
