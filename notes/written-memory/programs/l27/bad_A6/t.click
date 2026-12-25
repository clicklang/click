verifying "t.c";
resource u(d: int32*, o: int32*, c: int32) { owns o[0..c]; forall (k: int32) where 0 <= k and k < c { if o[k] == 0 { owns uninitialized(d[k..k + 1]); } } }
resource w(d: int32*, o: int32*, c: int32) { owns o[0..c]; forall (k: int32) where 0 <= k and k < c { if o[k] == 0 { owns d[k..k + 1]; } } }
extern int32 g(int32* d, int32* o, int32 c) { views w(d, o, c); ensures result == result; }
int32 f(int32* d, int32* o, int32 c) { owns u(d, o, c); ensures result == result; } by { unfold(u(d, o, c)); step_until(function.exit); fold(u(d, o, c)); close(); }
