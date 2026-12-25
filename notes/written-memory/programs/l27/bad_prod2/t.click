verifying "t.c";
void f(int32* p, uint64 n, uint64 c, uint64 i) { consumes p[0..n]; consumes uninitialized(p[n..c]); produces p[0..n+2]; produces uninitialized(p[n+2..c]); requires n <= c; requires c <= 1000; requires n + 2 <= c;  } by { step_until(function.exit); close(); }
