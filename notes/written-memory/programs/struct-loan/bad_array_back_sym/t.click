verifying "t.c";
extern void ca(struct rc* d, int32 n) { owns d[0..n]; }
void f(uint8* o, int32 n) { owns o[0..8 * n]; requires 1 <= n; requires n <= 100; requires aligned(o, 4); }
