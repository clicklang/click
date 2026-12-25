verifying "t.c";
resource bn(p: int32*, n: int32) { owns p[0..n]; }
void mess(int32* p) { consumes p[0..1]; produces uninitialized(p[0..1]); } by { step_until(function.exit); close(); }
int32 f(int32* p, int32 n) { requires 1 <= n; consumes p[0..n]; produces uninitialized(p[0..n]); ensures result == 0; } by { step(); step(); step(); step(); fold(bn(p, n)); loop { owns bn(p, n); invariant 0 <= i and i <= 2; decreases 2 - i; maintain by { unfold(bn(p, n)); step(); step(); step(); fold(bn(p, n)); close(); } } unfold(bn(p, n)); step(); close(); }
