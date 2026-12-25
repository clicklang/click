verifying "t.c";
extern void cp(struct rc* d) { owns *d; }
extern void g(uint8* q) { owns q[0..8]; }
void mid(uint8* o) { owns o[0..8]; requires aligned(o, 4); }
void f(uint8* o) { owns o[0..8]; requires aligned(o, 4); }
