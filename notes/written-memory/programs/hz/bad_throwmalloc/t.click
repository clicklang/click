verifying "t.c";
extern void w() throws int32 { ensures 0 == 0; }
int32 f(int32* q) throws int32 { owns uninitialized(q[1..2]); exceptional ensures q[1] == q[1]; }
