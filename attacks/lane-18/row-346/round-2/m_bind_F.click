verifying "m_bind_F.c";
spec enum P { N, S(int32*, int32), }
resource part(n: int32*, d: int32*) { field t: int32; views *n; owns d[0..*n]; }
resource vec(d: int32*) { field s: P; match s { P::N => { fact true; }, P::S(m, x) => { owns c: part(m, d); fact c.t == x; }, } }
void f(int32* n, int32* d, int32* slot) { owns v: vec(d); owns *n; requires v.s == P::S(n, 1); requires *n == 1; requires separate(v, memory(*slot)); } by { step(); have separate(v, memory(*slot)) by close(); step_until(function.exit); close(); }