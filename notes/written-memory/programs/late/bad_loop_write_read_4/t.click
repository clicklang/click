verifying "t.c";
resource v(p: int32*, k: int32) { if k > 0 { owns uninitialized(*p); } }
extern void trash(int32* p, int32 k) { owns v(p, k); ensures true; }
int32 g(int32* q, int32 k, int32 n) { requires 0 <= n; owns v(q, k); ensures result == result; } by { step(); step(); step(); loop { decreases n - i; owns v(q, k); invariant 0 <= i and i <= n; maintain by { branch { true => { unfold(v(q, k)); step(); step(); fold(v(q, k)); } false => { } } step(); close(); } } step(); close(); }
