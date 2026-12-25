verifying "t.c";
resource v(p: int32*, k: int32) { if k > 0 { owns uninitialized(*p); } }
extern void trash(int32* p, int32 k) { owns v(p, k); ensures true; }
int32 g(int32* q, int32 k, int32 m) { owns v(q, k); ensures result == result; } by { step(); branch { true => { branch { true => { unfold(v(q, k)); step(); fold(v(q, k)); } false => { } } } false => { } } branch { true => { unfold(v(q, k)); step(); step(); fold(v(q, k)); close(); } false => { } } step(); close(); }
