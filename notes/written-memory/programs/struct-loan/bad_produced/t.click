verifying "t.c";
extern void cp(struct rc* d) { consumes uninitialized(*d); produces *d; }
extern void g(uint8* q) { owns q[0..8]; }
void f(uint8* o) { consumes uninitialized(o[0..8]); produces o[0..8]; requires aligned(o, 4); }
