verifying "t.c";
extern void w(int32* q) { owns uninitialized(q[1..2]); }
int32 f(int32* q) { owns q[1..2]; }
