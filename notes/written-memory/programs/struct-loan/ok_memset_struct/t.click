verifying "t.c";
extern void cp(struct rc* d) { owns *d; }
int32 f(struct rc* d) { consumes uninitialized(*d); produces *d; ensures result == result; }
