pub trait Shape { fn area(&self, scale: i32) -> i32; }
pub struct Square { pub side: i32 }
impl Shape for Square { fn area(&self, scale: i32) -> i32 { let mut n = 0; while n < 1 { n = 0; } n } }
pub fn total<T: Shape>(shape: &T, scale: i32) -> i32 { shape.area(scale) }
pub fn run(scale: i32) -> i32 { let square = Square { side: 1 }; total(&square, scale) }
