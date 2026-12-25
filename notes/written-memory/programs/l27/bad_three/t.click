verifying "t.c";
int32 f(int32* p, uint64 n, uint64 c, uint64 i) { owns p[0..n]; owns uninitialized(p[n..c]); owns p[c..1000]; requires n <= c; requires c <= 1000; requires n < c; requires i < 1000; ensures result == result; } by { step_until(function.exit); close(); }
