verifying "t.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
void f(uint8* p, int32 n) { consumes uninitialized(p[0..3]); produces p[0..3]; requires 3 <= n; requires n <= 1000; } by { step_until(loop(0).entry); loop { decreases 3 - to_integer(j); invariant 0 <= j and j <= 3; invariant defined(p[0]); invariant defined(p[1]); invariant defined(p[2]); owns p[0..3]; initialize by close(); maintain by { step(); step(); step();  close(); } } step_until(function.exit); close(); }
uint8 top() { ensures 0 == 0; }
