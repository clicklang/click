verifying "lib.rs";
trait defbad::S { fn n(&self) -> i32 { ensures result == 3; } fn m(&self) -> i32 { ensures result == 1; } by { step_until(function.exit); close(); } }
impl defbad::S for defbad::A { fn n(&self) -> i32 { ensures result == 3; } }
fn defbad::main2(a: &defbad::A) -> i32 { ensures result == 1; }
