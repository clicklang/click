verifying "m_bindown_F.c";
spec enum P { N, S(int32*), }
resource vec(d: int32*) { field s: P; match s { P::N => { fact true; }, P::S(m) => { owns *m; owns d[0..*m]; }, } }
void f(int32* n, int32* d, int32* slot) { owns v: vec(d); consumes d[1..2]; requires v.s == P::S(n); requires *n == 1; requires slot == &d[1]; requires separate(v, memory(*slot)); } by { unfold(v); step(); let v = fold(vec(d), { s: P::S(n) }); have separate(v, memory(*slot)) by close(); step_until(function.exit); close(); }