verifying "t.c";
extern void cp(struct rc* d) { owns *d; }
extern void g(uint8* q) { owns q[0..8]; }
void f(uint8* o, int32 n) { owns o[0..n]; requires 8 <= n; requires aligned(o, 4); }
