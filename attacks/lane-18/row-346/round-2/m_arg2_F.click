verifying "m_arg2_F.c";
spec enum Sh { A, B(int32), }
resource part(n: int32*, d: int32*) { field t: int32; views *n; owns d[0..*n]; }
resource vec(a: struct h*) { field s: Sh; match s { Sh::A => { fact true; }, Sh::B(x) => { owns a->n; owns a->d; owns c: part(a->n, a->d); fact c.t == x; }, } }
void f(struct h* a, int32* n, int32* slot) { owns v: vec(a); owns *n; requires *n == 1; requires separate(v, memory(*slot)); } by { step(); have separate(v, memory(*slot)) by close(); step_until(function.exit); close(); }