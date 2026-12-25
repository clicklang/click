verifying "t.c";
extern void ca(struct rc* d, int32 n) { owns d[0..n]; }
extern void g(uint8* q, int32 n) { owns q[0..n]; }
void f(struct rc* d, int32 n) { owns d[0..n]; requires 1 <= n; requires n <= 100; }
