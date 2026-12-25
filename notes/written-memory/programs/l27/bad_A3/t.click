verifying "t.c";
resource u(d: int32*, o: int32*, c: int32) { owns o[0..c]; forall (k: int32) where 0 <= k and k < c { if o[k] == 0 { owns uninitialized(d[k..k + 1]); } } }
resource w(d: int32*, o: int32*, c: int32) { owns o[0..c]; forall (k: int32) where 0 <= k and k < c { if o[k] == 0 { owns d[k..k + 1]; } } }
resource nu(d: int32*, o: int32*, c: int32) { owns u(d, o, c); }
resource nw(d: int32*, o: int32*, c: int32) { owns w(d, o, c); }
void f(int32* d, int32* o, int32 c) { consumes nu(d, o, c); produces nw(d, o, c); } by { unfold(nu(d, o, c)); unfold(u(d, o, c)); step_until(function.exit); fold(w(d, o, c)); fold(nw(d, o, c)); close(); }
