verifying "t.c";
resource bufu(q: int32*) { owns uninitialized(q[1..2]); }
extern void w(int32* q) throws int32 { consumes q[1..2]; produces bufu(q); }
int32 f(int32* q) throws int32 { consumes uninitialized(q[1..2]); produces bufu(q); exceptional ensures defined(q[1]); }
