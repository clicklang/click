verifying "lib.rs";
trait shapes::Shape { fn area(&self, scale: i32) -> i32 { ensures 0 == 1; } }
impl shapes::Shape for shapes::Square { fn area(&self, scale: i32) -> i32 diverges { ensures 0 == 1; } by { step_until(loop(0).entry); loop diverges { invariant n == 0; } step_until(function.exit); close(); } }
fn shapes::total<T: shapes::Shape>(shape: &T, scale: i32) -> i32 { ensures 0 == 1; }
fn shapes::run(scale: i32) -> i32 { ensures 0 == 1; }
