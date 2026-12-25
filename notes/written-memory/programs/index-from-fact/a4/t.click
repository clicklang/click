verifying "t.c";
resource arr(p: int32*, n: int32) { owns p[0..n]; }
extern void h(int32* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
void f(int32* p, int32 n, int32 i, int32 j) { requires i == j; requires 0 <= i; requires i < n; owns arr(p, n); ensures 0 == 0; } by { unfold(arr(p, n)); step_until(function.exit); fold(arr(p, n)); close(); }
