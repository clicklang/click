verifying "glob_V.c";
resource bb(b: struct box*) { owns b->p; owns b->p[0..1]; owns allocation(b->p, 4); }
resource outer(b: struct box*) { owns bb(b); }
resource outer2(b: struct box*) { owns outer(b); }
resource cell(h: int32*) { field w: int32; owns h[0..1]; owns allocation(h, 4); }
resource gg() { owns g; owns g[0..1]; owns allocation(g, 4); }
extern void sg() { owns gg(); }
int32 f(struct box* b, struct box* c, int32** a, int32* q, int32 k) { owns gg(); owns q[0..1]; ensures result == 0 or result == 1; }
