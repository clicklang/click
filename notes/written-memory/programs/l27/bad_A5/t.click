verifying "t.c";
resource u(d: int32*, o: int32*, c: int32) { owns o[0..c]; forall (k: int32) where 0 <= k and k < c { if o[k] == 0 { owns uninitialized(d[k..k + 1]); } } }
resource w(d: int32*, o: int32*, c: int32) { owns o[0..c]; forall (k: int32) where 0 <= k and k < c { if o[k] == 0 { owns d[k..k + 1]; } } }
void f(int32* d, int32* o) { consumes uninitialized(d[0..1]); consumes uninitialized(o[0..1]); produces w(d, o, 1); } by { step_until(function.exit); have forall (k: int32) { 0 <= k and k < 1 implies o[k] == 0 } by { intro(k) { intro() { have k == 0 by { close(); } close(); } } } fold(u(d, o, 1)[..]); fold(w(d, o, 1)); close(); }
