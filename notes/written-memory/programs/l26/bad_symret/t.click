verifying "t.c";
resource bn(p: int32*, n: int32) { owns p[0..n]; }
void f(int32* p, int32 n) { requires 1 <= n; consumes uninitialized(p[0..n]); produces bn(p, n); } by { step_until(function.exit); fold(bn(p, n)); close(); }
