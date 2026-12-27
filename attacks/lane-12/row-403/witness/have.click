verifying "w.c";
resource bb(b: struct box*) { let q: int32* where b->p == q; owns b->p; owns q[0..1]; owns allocation(q, 4); }
extern void renew(struct box* b) { owns bb(b); }
int32 f(struct box* b, int32* q) { owns bb(b); ensures result == 0 or result == 1; } by { step(); have b->p == old(b->p) by close(); step_until(function.exit); close(); }
