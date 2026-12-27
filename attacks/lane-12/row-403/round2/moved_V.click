verifying "moved_V.c";
resource bb(b: struct box*) { owns b->p; owns b->p[0..1]; owns allocation(b->p, 4); }
resource outer(b: struct box*) { owns bb(b); }
resource outer2(b: struct box*) { owns outer(b); }
resource cell(h: int32*) { field w: int32; owns h[0..1]; owns allocation(h, 4); }
extern void renew(struct box* b) { owns bb(b); }
extern void mv(struct box* b, struct box* c) { consumes bb(b); consumes c->p; produces bb(c); produces b->p; }
int32 f(struct box* b, struct box* c, int32** a, int32* q, int32 k) { consumes bb(b); consumes c->p; produces bb(c); produces b->p; owns q[0..1]; ensures result == 0 or result == 1; }
