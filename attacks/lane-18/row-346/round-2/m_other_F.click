verifying "m_other_F.c";
spec enum Sh { A, B(int32), }
resource part(n: int32*, d: int32*) { field t: int32; views *n; owns d[0..*n]; }
resource vec(n: int32*, d: int32*) { field s: Sh; match s { Sh::A => { owns *n; }, Sh::B(x) => { owns c: part(n, d); fact c.t == x; }, } }
void f(int32* n, int32* d, int32* slot) { owns v: vec(n, d); owns *n; requires v.s == Sh::B(1); requires *n == 1; requires separate(v, memory(*slot)); } by { step(); have separate(v, memory(*slot)) by close(); step_until(function.exit); close(); }