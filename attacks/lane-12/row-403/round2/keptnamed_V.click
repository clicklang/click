verifying "keptnamed_V.c";
resource bb(b: struct box*) { owns b->p; owns b->p[0..1]; owns allocation(b->p, 4); }
resource outer(b: struct box*) { owns bb(b); }
resource outer2(b: struct box*) { owns outer(b); }
resource cell(h: int32*) { field w: int32; owns h[0..1]; owns allocation(h, 4); }
extern void renew(struct box* b) { owns bb(b); }
int32 f(struct box* b, struct box* c, int32** a, int32* q, int32 k) { owns bb(b); owns a[0..4]; requires 0 <= k and k < 4; owns q[0..1]; ensures result == 0 or result == 1; }
