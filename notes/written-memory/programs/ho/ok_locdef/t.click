target "x86_64-unknown-linux-gnu"; runtime "modeled-pthread"; verifying "t.c";
extern void may() throws int32 { ensures 0 == 0; }
int32 f(int32* p) throws int32 { owns uninitialized(p[0..1]); ensures result == 0; exceptional ensures defined(p[0]); }
