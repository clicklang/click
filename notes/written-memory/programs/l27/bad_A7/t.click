verifying "t.c";
resource u(d: int32*, o: int32*, c: int32) { owns o[0..c]; forall (k: int32) where 0 <= k and k < c { if o[k] == 0 { owns uninitialized(d[k..k + 1]); } } }
resource w(d: int32*, o: int32*, c: int32) { owns o[0..c]; forall (k: int32) where 0 <= k and k < c { if o[k] == 0 { owns d[k..k + 1]; } } }
int32 f(int32* d, int32* o, int32 c, int32 i) { consumes u(d, o, c); requires forall (k: int32) { 0 <= k and k < c implies o[k] == 0 }; produces uninitialized(d[0..c]); requires 0 <= i and i < c; requires o[i] == 0; ensures result == result; } by { unfold(u(d, o, c)); have forall (k: int32) { 0 <= k and k < c implies o[k] == 0 } by { close(); } unfold(w(d, o, c)[..]); step_until(function.exit); close(); }
