verifying "t.c";
int32 f(int32* p, uint64 n, uint64 c, uint64 i) { owns p[0..n]; owns uninitialized(p[n..c]); requires n <= c; requires c <= 1000; requires i == n; requires n < c; ensures result == result; } by { step_until(function.exit); close(); }
