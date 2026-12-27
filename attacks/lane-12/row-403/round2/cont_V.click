verifying "cont_V.c";
resource bb(b: struct box*) { owns b->p; owns b->p[0..1]; owns allocation(b->p, 4); }
resource outer(b: struct box*) { owns bb(b); }
resource outer2(b: struct box*) { owns outer(b); }
resource cell(h: int32*) { field w: int32; owns h[0..1]; owns allocation(h, 4); }
extern void both(struct box* b, struct box* c) { owns b->p; owns bb(c); }
int32 f(struct box* b, struct box* c, int32** a, int32* q, int32 k) { owns b->p; owns bb(c); owns q[0..1]; ensures result == 0 or result == 1; }
