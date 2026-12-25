verifying "t.c";
resource g(p: int32*, n: uint64, c: uint64) { owns p[0..n]; owns uninitialized(p[n..c]); }
void f(int32* p, uint64 n, uint64 c, uint64 i) { consumes g(p, n, c); produces g(p, n + 1, c); requires n <= c; requires c <= 1000; requires n < c;  } by { unfold(g(p, n, c)); step_until(function.exit); fold(g(p, n + 1, c)); close(); }
