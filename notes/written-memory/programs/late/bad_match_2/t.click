verifying "t.c";
spec enum M { A, B }
resource m(p: int32*) { field s: M; match s { M::A => { owns *p; }, M::B => { owns uninitialized(*p); }, } }
int32 g(int32* p) { owns x: m(p); ensures x.s == old(x.s); ensures result == result; } by { match x.s { M::A => { unfold(x); step_until(function.exit); let x = fold(m(p), { s: M::A }); close(); }, M::B => { unfold(x); step_until(function.exit); let x = fold(m(p), { s: M::B }); close(); }, } }
