verifying "a.rs";
trait a::Keep<T> { fn keep(&self) -> i32 { ensures 0 == 0; } }
trait a::Keep<i32> { fn keep(&self) -> i32 { ensures result == 1; } }
impl<T> a::Keep<T> for a::Echo { fn keep(&self) -> i32 { ensures result == 2; } }
fn a::ask<K: a::Keep<i32>>(k: &K) -> i32 { ensures result == 1; }
fn a::run() -> i32 { ensures result == 1; }
