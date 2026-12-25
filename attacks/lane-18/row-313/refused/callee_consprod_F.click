verifying "callee_consprod_F.c";
resource vec(n: int32*, d: int32*) { field tag: int32; owns *n; owns d[0..*n]; }
void g(int32* n, int32* d) { consumes v: vec(n, d); consumes d[1..2]; requires *n == 1; produces w: vec(n, d); ensures *n == 2; ensures w.tag == old(v.tag); } by { unfold(v); step(); let w = fold(vec(n, d), { tag: v.tag }); step_until(function.exit); close(); }
void f(int32* n, int32* d, int32* slot) { consumes v: vec(n, d); consumes d[1..2]; requires *n == 1; requires slot == &d[1]; requires separate(v, memory(*slot)); produces *n; produces d[0..2]; }
by { let { w: w } = step(g, { v: v }); have separate(w, memory(*slot)) by close(); unfold(w); step_until(function.exit); close(); }