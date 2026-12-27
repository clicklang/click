verifying "lpnamed_V.c";
resource bb(b: struct box*) { owns b->p; owns b->p[0..1]; owns allocation(b->p, 4); }
resource outer(b: struct box*) { owns bb(b); }
resource outer2(b: struct box*) { owns outer(b); }
resource cell(h: int32*) { field w: int32; owns h[0..1]; owns allocation(h, 4); }
extern int32* re(int32* n) { consumes o: cell(n); produces r: cell(result); }
int32 f(struct box* b, struct box* c, int32** a, int32* q, int32 k) { owns a[0..1]; consumes o: cell(a[0]); produces d: cell(a[0]); owns q[0..1]; ensures result == 0 or result == 1; } by { step_until(loop(0).entry); loop { invariant 0 <= i and i <= 3; decreases 3 - i; owns o: cell(n); } step_until(function.exit); close(); }
