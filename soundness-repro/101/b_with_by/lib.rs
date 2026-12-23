pub trait S { fn n(&self) -> i32; fn m(&self) -> i32 { 1 } }
pub struct A { x: i32 }
impl S for A { fn n(&self) -> i32 { 3 } }
pub fn main2(a: &A) -> i32 { a.m() }
