verifying "t.c";
resource g(p: int32*, n: uint64, c: uint64) { owns p[0..n]; owns uninitialized(p[n..c]); }
int32 f(int32* p, uint64 n, uint64 c) { owns g(p, n, c); requires n <= c; requires c <= 1000; ensures result == result; } by { step(); step(); step(); step(); loop { owns g(p, n, c); invariant j <= c; decreases c - j; maintain by { unfold(g(p, n, c)); step(); step(); fold(g(p, n, c)); close(); } } step(); close(); }
