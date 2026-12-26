verifying "t.c";
resource bn(o: int32*, n: uint64) { owns o[0..n]; }
void f(int32* o, int32* s, uint64 n) { consumes uninitialized(o[0..n]); views s[0..n]; requires 1 <= n; requires n <= 100; produces bn(o, n); } by { step_until(function.exit); fold(bn(o, n)); close(); }
