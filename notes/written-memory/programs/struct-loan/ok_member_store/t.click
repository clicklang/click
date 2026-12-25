verifying "t.c";
int32 f(struct rc* d) { consumes uninitialized(*d); produces *d; ensures result == 2; }
