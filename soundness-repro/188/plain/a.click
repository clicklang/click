verifying "a.c";
extern int32** mk(int32* p) { produces *result; ensures *result == p; }
extern void dropp(int32** p) { consumes *p; }
int32 f(int32* o) { owns *o; ensures result == 3; }
