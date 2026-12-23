verifying "t.c";
extern void h(int32 x) throws int32 { ensures true; exceptional ensures true; }
int32 run(int32 n) throws int32 { ensures result == 0; }
