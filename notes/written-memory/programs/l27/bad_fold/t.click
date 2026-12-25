verifying "t.c";
resource g(p: int32*, n: uint64, c: uint64) { owns p[0..n]; owns uninitialized(p[n..c]); }
void f(int32* p, uint64 n, uint64 c, uint64 i) { consumes uninitialized(p[0..c]); produces g(p, n, c); requires n <= c; requires c <= 1000; requires 0 < n;  } by { step_until(function.exit); fold(g(p, n, c)); close(); }
