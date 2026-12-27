verifying "lpcallfree_V.c";
resource bb(b: struct box*) { owns b->p; owns b->p[0..1]; owns allocation(b->p, 4); }
resource outer(b: struct box*) { owns bb(b); }
resource outer2(b: struct box*) { owns outer(b); }
resource cell(h: int32*) { field w: int32; owns h[0..1]; owns allocation(h, 4); }
extern int32* mk() { produces result[0..1]; produces allocation(result, 4); }
extern void dr(int32* n) { consumes n[0..1]; consumes allocation(n, 4); }
int32 f(struct box* b, struct box* c, int32** a, int32* q, int32 k) {  owns q[0..1]; ensures result == 0 or result == 1; } by { step_until(loop(0).entry); loop { invariant 0 <= n and n <= 2; decreases 2 - n; } step_until(function.exit); close(); }
