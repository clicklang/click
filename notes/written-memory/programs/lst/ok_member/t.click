verifying "t.c";
resource w(d: int32*, n: int32) { owns d[0..n]; }
resource u(d: int32*, n: int32) { owns uninitialized(d[0..n]); }
extern void h(int32* p) { consumes *p; produces uninitialized(*p); }
void f(int32* d, int32 n) { requires 1 <= n; requires n <= 100; consumes w(d, n); produces u(d, n); } by { unfold(w(d, n)); step_until(function.exit); fold(u(d, n)); close(); }
