verifying "t.c";
extern void cp(struct rc* d) { owns *d; }
extern void g(uint8* q) { owns q[0..8]; }
void f(struct rc* d) { consumes uninitialized(*d); produces *d; }
