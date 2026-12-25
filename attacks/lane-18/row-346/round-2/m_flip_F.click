verifying "m_flip_F.c";
spec enum Sh { A, B(int32), }
resource part(n: int32*, d: int32*) { field t: int32; owns *n; owns d[0..*n]; }
resource vec(n: int32*, d: int32*) { field s: Sh; match s { Sh::A => { owns *n; owns d[0..1]; }, Sh::B(x) => { owns c: part(n, d); fact c.t == x; }, } }
void f(int32* n, int32* d, int32* slot) { owns v: vec(n, d); consumes d[1..2]; requires v.s == Sh::B(7); requires *n == 1; requires separate(v, memory(*slot)); } by { let { c: c } = unfold(v); with(c) { step(); } let v = fold(vec(n, d), { s: Sh::B(7), c: c }); have separate(v, memory(*slot)) by close(); step_until(function.exit); close(); }