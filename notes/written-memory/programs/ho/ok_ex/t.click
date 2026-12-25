target "x86_64-unknown-linux-gnu"; runtime "modeled-pthread"; verifying "t.c";
extern void may() throws int32 { ensures 0 == 0; }

int32 f(struct h* q) throws int32 { owns *q; owns allocation(q->p, 4); owns q->p[0..1]; ensures result == 0; } 
