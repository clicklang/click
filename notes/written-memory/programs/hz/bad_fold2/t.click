verifying "t.c";
resource bufu(q: int32*) { owns uninitialized(q[1..2]); }
extern void w(int32* q) throws int32 { owns bufu(q); }
int32 f(int32* q) throws int32 { owns bufu(q); exceptional ensures defined(q[1]); } by { unfold(bufu(q)); step(); fold(bufu(q)); step(); unfold(bufu(q)); step(); fold(bufu(q)); step(); close(); }
