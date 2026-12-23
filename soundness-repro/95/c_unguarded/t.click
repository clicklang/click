verifying "t.c";
void mk(int32* p) { consumes uninitialized(p[0..1]); produces p[0..1]; }
