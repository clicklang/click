verifying "t.c";
extern void init(int32* p) { consumes uninitialized(p[0..2]); produces p[0..2]; }
resource two(p: int32*) { owns p[0..2]; }
resource raw(p: int32*) { owns uninitialized(p[0..2]); }
int32 f(int32 k) { requires 0 <= k; requires k < 2; ensures result == result; } by { step_until(loop(0).entry); fold(two(&x[0])); fold(raw(&y[0])); fold(raw(&u[0])); loop { decreases 3 - to_integer(j); invariant 0 <= j and j <= 3; owns two(&x[0]); owns raw(&y[0]); owns raw(&u[0]); initialize by close(); maintain by { unfold(two(&x[0])); unfold(raw(&y[0])); unfold(raw(&u[0])); step(); fold(two(&x[0])); step(); fold(raw(&y[0])); fold(raw(&u[0])); step(); close(); } } step_until(function.exit); close(); }
