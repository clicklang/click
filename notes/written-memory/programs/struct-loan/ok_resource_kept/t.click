verifying "t.c";
resource rr(d: struct rc*) { owns *d; }
extern void cr(struct rc* d) { owns rr(d); }
extern void g(uint8* q) { owns q[0..8]; }
void f(struct rc* d) { owns rr(d); } by { step(); unfold(rr(d)); step(); fold(rr(d)); step_until(function.exit); close(); }
