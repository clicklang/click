verifying "t.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
resource buf(p: uint8*, n: int32, c: int32) { fact 0 <= n; fact n <= c; owns p[0..n]; owns uninitialized(p[n..c]); }
void f(uint8* p, int32 i, int32 n) { requires 0 <= i; requires i < n; requires n <= 100; consumes buf(p, i, n); produces buf(p, i + 1, n); ensures 0 == 0; } by { unfold(buf(p, i, n)); step_until(call(0).entry); fold(buf(p, i + 1, n)); unfold(buf(p, i + 1, n)); step(); step(); step_until(function.exit); fold(buf(p, i + 1, n)); close(); }
uint8 top() { ensures 0 == 0; } by { step_until(call(0).entry); fold(buf(&a[0], 0, 2)); step(); unfold(buf(&a[0], 1, 2)); step_until(function.exit); close(); }
