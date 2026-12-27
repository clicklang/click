verifying "wrap_V.c";
resource bb(b: struct box*) { let q: int32* where b->p == q; owns b->p; owns q[0..1]; owns allocation(q, 4); }
resource outer(b: struct box*) { owns bb(b); }
resource outer2(b: struct box*) { owns outer(b); }
abstract resource hid(b: struct box*);
extern void renew(struct box* b) { owns bb(b); }
extern void renew_open(struct box* b) { owns b->p; owns b->p[0..1]; owns allocation(b->p, 4); }
extern void renew_outer(struct box* b) { owns outer2(b); }
extern void leak(struct box* b) { owns b->p; }
extern void wrap(struct box* b) { consumes bb(b); produces outer2(b); }
extern void hide(struct box* b) { consumes bb(b); produces hid(b); }
extern void show(struct box* b) { consumes hid(b); produces bb(b); }
extern void move(struct box* b, struct box* c) { consumes bb(b); consumes c->p; produces bb(c); produces b->p; }
extern int32* peek(struct box* b) { views bb(b); }
extern int32* peekeq(struct box* b) { views bb(b); ensures result == b->p; }
extern void fill(struct box* b) { consumes b->p; produces bb(b); }
extern void other(int32* x) { owns *x; }
int32 f(struct box* b, struct box* c, int32** g, int32* q, int32* s, int32 k) { consumes bb(b); produces outer2(b); views q[0..1]; ensures result == 0 or result == 1; } by { step(); step(); step(); unfold(outer2(b)); unfold(outer(b)); step(); step(); fold(outer(b)); fold(outer2(b)); step_until(function.exit); close(); }
