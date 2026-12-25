verifying "t.c";
resource v(p: int32*, k: int32) { if k > 0 { owns uninitialized(*p); } }
extern void trash(int32* p, int32 k) { owns v(p, k); ensures true; }
int32 g(int32 k) { ensures result == result; } by { step(); step(); fold(v(&x, k)); if k > 0 { unfold(v(&x, k)); step_until(function.exit); close(); } else { step_until(function.exit); unfold(v(&x, k)); close(); } }
