verifying "v.rs";
resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
fn set(n: &mut i32) { owns *n; ensures *n == 2; } by { step_until(function.exit); close(); }
fn viacall(n: &mut i32, d: &mut i32) { owns vec(n, d); consumes d[1..2]; requires *n == 1; requires separate(vec(n, d), memory(d[1..2])); } by { with (vec(n, d)) { step(); step(); step(); step(); step(); step(); step(); step(); step(); step(); have *n == 2 by close(); } have separate(vec(n, d), memory(d[1..2])) by close(); step_until(function.exit); close(); }