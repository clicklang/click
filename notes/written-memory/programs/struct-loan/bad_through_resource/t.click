verifying "t.c";
resource rr(d: struct rc*) { owns *d; }
extern void cr(struct rc* d) { owns rr(d); }
void f(uint8* o, struct rc* d) { owns o[0..8]; requires o == (d as (uint8*)); requires aligned(d, 4); } by { fold(rr(d)); step(); unfold(rr(d)); step_until(function.exit); close(); }
