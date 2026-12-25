verifying "t.c";
extern void w(int32* q) throws int32 { owns q[1..2]; }
int32 f(int32* q) throws int32 { owns uninitialized(q[0..4]); exceptional ensures defined(q[1]); }
