verifying "outer_V.c";
resource bb(b: struct box*) { owns b->p; owns b->p[0..1]; owns allocation(b->p, 4); }
resource outer(b: struct box*) { owns bb(b); }
resource outer2(b: struct box*) { owns outer(b); }
resource cell(h: int32*) { field w: int32; owns h[0..1]; owns allocation(h, 4); }
extern void ro(struct box* b) { owns outer2(b); }
int32 f(struct box* b, struct box* c, int32** a, int32* q, int32 k) { owns outer2(b); owns q[0..1]; ensures result == 0 or result == 1; } by { step(); unfold(outer2(b)); unfold(outer(b)); unfold(bb(b)); step(); step(); fold(bb(b)); fold(outer(b)); fold(outer2(b)); step_until(function.exit); close(); }
