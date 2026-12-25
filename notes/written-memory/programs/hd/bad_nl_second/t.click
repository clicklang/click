verifying "t.c";
extern void h(uint8* p) { consumes p[0..1]; produces uninitialized(p[0..1]); ensures 0 == 0; }
extern void g(uint8* p) { owns *p; }
void f(uint8* p, int32 n, int32 c) { owns p[0..n]; requires 3 <= n; requires n <= 1000; } by { step(); step(); step(); branch { true => { step(); } false => { step(); } } step_until(function.exit); close(); }
uint8 top() { ensures 0 == 0; }
