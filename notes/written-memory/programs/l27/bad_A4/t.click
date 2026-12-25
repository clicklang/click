verifying "t.c";
spec enum M { A, B }
resource u(d: int32*, o: int32*, c: int32) { owns o[0..c]; forall (k: int32) where 0 <= k and k < c { if o[k] == 0 { owns uninitialized(d[k..k + 1]); } } }
resource w(d: int32*, o: int32*, c: int32) { owns o[0..c]; forall (k: int32) where 0 <= k and k < c { if o[k] == 0 { owns d[k..k + 1]; } } }
resource m(d: int32*, o: int32*, c: int32) { field s: M; match s { M::A => { owns u(d, o, c); }, M::B => { owns w(d, o, c); }, } }
void f(int32* d, int32* o, int32 c) { consumes u(d, o, c); produces x: m(d, o, c); ensures x.s == M::B; } by { unfold(u(d, o, c)); step_until(function.exit); fold(w(d, o, c)); let x = fold(m(d, o, c), { s: M::B }); close(); }
