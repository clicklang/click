verifying "lib.rs";
trait shapes::Shape { fn area(&self, scale: i32) -> i32 { ensures result == 7; } }
impl shapes::Shape for shapes::Square { fn area(&self, scale: i32) -> i32 { ensures result == 7; } }
fn shapes::total<T: shapes::Shape>(shape: &T, scale: i32) -> i32 { ensures result == 7; }
fn shapes::run(scale: i32) -> i32 { ensures result == 7; }
