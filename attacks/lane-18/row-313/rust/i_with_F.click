verifying "v.rs";
resource vec(n: int32*, d: int32*) { field tag: int32; owns *n; owns d[0..*n]; }
fn grow(n: &mut i32, d: &mut i32) { owns v: vec(n, d); consumes d[1..2]; requires *n == 1; requires separate(v, memory(d[1..2])); } by { with(v) { step(); step(); step(); step(); step(); step(); step(); step();  } have separate(v, memory(d[1..2])) by close(); step_until(function.exit); close(); }