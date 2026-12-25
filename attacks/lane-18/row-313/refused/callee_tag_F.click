verifying "callee_tag_F.c";
resource vec(n: int32*, d: int32*) { field tag: int32; owns *n; owns d[0..*n]; }
void g(int32* n, int32* d) { owns v: vec(n, d); consumes d[1..2]; requires *n == 1; ensures v.tag == old(v.tag); } by { unfold(v); step(); fold(v); step_until(function.exit); close(); }
void f(int32* n, int32* d, int32* slot) { owns v: vec(n, d); consumes d[1..2]; requires *n == 1; requires slot == &d[1]; requires separate(v, memory(*slot)); }
by { step(); have separate(v, memory(*slot)) by close(); step_until(function.exit); close(); }