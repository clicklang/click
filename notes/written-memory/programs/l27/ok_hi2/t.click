verifying "t.c";
int32 f(int32* p, uint64 n, uint64 c, uint64 i) { owns uninitialized(p[0..n]); owns p[n..c]; requires n <= c; requires c <= 1000; requires n <= i; requires i < c; ensures result == result; } by { step_until(function.exit); close(); }
