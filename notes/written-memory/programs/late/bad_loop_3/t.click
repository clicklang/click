verifying "t.c";
resource box(p: int32*) { if p != 0 { owns uninitialized(p[0..1]); } }
int32 g(int32* q, int32 n) { requires 0 <= n; owns box(q); ensures result == result; } by { step(); step(); step(); step(); loop { decreases n - i; owns box(q); invariant 0 <= i and i <= n; maintain by { branch { true => { unfold(box(q)); step(); fold(box(q)); } false => { } } step(); close(); } } step(); close(); }
