verifying "t.c";
extern void cp(struct rc* d) { owns *d; }
extern void g(uint8* q) { owns q[0..8]; }
void f(uint8* o, struct rc* s) { owns o[0..8]; owns *s; requires aligned(o, 4); }
