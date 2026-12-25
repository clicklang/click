verifying "fold_there_unfold_here_F.c";
resource vec(n: int32*, d: int32*) { field tag: int32; owns *n; owns d[0..*n]; }
void g(int32* n, int32* d) { consumes *n; consumes d[0..1]; produces v: vec(n, d); ensures *n == 1; } by { step(); let v = fold(vec(n, d), { tag: 0 }); step_until(function.exit); close(); }
void f(int32* n, int32* d, int32* slot) { consumes *n; consumes d[0..2]; requires slot == &d[1]; }
by { let { v: v } = step(g); have separate(v, memory(*slot)) by close(); unfold(v); step(); fold(v); have separate(v, memory(*slot)) by close(); step_until(function.exit); close(); }