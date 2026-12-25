pub trait Keep<T> { fn keep(&self) -> i32; }
pub struct Echo;
impl<T> Keep<T> for Echo { fn keep(&self) -> i32 { 2 } }
pub fn ask<K: Keep<i32>>(k: &K) -> i32 { k.keep() }
pub fn run() -> i32 { let e = Echo; ask(&e) }
