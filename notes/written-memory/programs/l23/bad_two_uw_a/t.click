verifying "t.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
resource two(p: uint8*, a: int32, n: int32) { fact 0 <= a; fact a <= n; owns uninitialized(p[0..a]); owns p[a..n]; }
void f(uint8* p, int32 a, int32 n) { requires 1 <= a; requires a < n; requires n <= 100; owns two(p, a, n); requires defined(a + 1); } by { unfold(two(p, a, n)); fold(two(p, a, n)); unfold(two(p, a, n)); step(); step_until(function.exit); fold(two(p, a, n)); close(); }
