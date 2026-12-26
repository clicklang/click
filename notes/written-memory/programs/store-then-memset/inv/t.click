verifying "t.c";
extern void init(int32* p) { consumes uninitialized(p[0..2]); produces p[0..2]; }
int32 f(int32 k) { requires 0 <= k; requires k < 2; ensures result == result; } by { step_until(loop(0).entry); loop { decreases 3 - to_integer(j); invariant 0 <= j and j <= 3; invariant forall (i: int32) { 0 <= i and i < 2 implies defined(x[i]) }; initialize by close(); maintain by { step(); step(); step();  close(); } } step_until(function.exit); close(); }
