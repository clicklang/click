verifying "t.c";
extern void cp(struct rc* d) { owns *d; }
void f(struct rc* d) { consumes uninitialized(*d); produces *d; }
