verifying "t.c";
extern void g(int32* p, uint64 n) { consumes uninitialized(p[0..n]); produces p[0..n]; }
int32 f(int32* p, uint64 n) { consumes uninitialized(p[0..n]); produces p[0..n]; requires 0 < n; requires n < 100; ensures result == result; } by { step_until(function.exit); close(); }
