verifying "al.c"; resource bb(b: struct box*) { owns b->p; owns b->p[0..1]; owns allocation(b->p, 4); }
void put(struct box* b, struct box* c) { owns b->p; owns bb(c); } by { unfold(bb(c)); step(); step(); if n == 0 { step_until(function.exit); fold(bb(c)); close(); } else { step_until(function.exit); fold(bb(c)); close(); } }
int32 g(struct box* b, struct box* c, int32* q) { owns b->p; owns bb(c); }
