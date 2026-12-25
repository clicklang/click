verifying "t.c";
resource bn(p: int32*, n: int32) { owns p[0..n]; }
void hide(int32* p, int32 n) { requires 1 <= n; consumes uninitialized(p[0..n]); produces bn(p, n); } by { step_until(function.exit); fold(bn(p, n)); close(); }
int32 get(int32* p, int32 n) { requires 1 <= n; owns bn(p, n); ensures result == old(*p); ensures *p == old(*p); } by { unfold(bn(p, n)); step(); fold(bn(p, n)); close(); }
int32 f() { ensures result == 1; } by { step(); step(); step(); step(); step(); step(); step(); step(); unfold(bn(&x, 1)); step_until(function.exit); close(); }
