verifying "t.c";
resource v(p: int32*, k: int32) { if k > 0 { owns uninitialized(*p); } }
extern void trash(int32* p, int32 k) { owns v(p, k); ensures true; }
int32 g(int32* q, int32 k) { owns v(q, k); ensures result == result; } by { if k > 0 { step(); step(); unfold(v(q, k)); step(); fold(v(q, k)); step(); unfold(v(q, k)); step_until(function.exit); fold(v(q, k)); close(); } else { step_until(function.exit); close(); } }
