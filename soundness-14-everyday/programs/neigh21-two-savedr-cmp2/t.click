verifying "t.c";
resource held(o: struct o*) { field q: int32*; owns *o; owns *(o->p); owns allocation(o->p, 4); fact o->p != 0; fact o->r + 1 == o->p; fact o->t == o->p + 1; }
extern void del(struct o* b) { consumes h: held(b); produces *b; }
extern void use(int32* z) { owns z[0..1]; }
extern void idle(struct o* b) { owns *b; ensures b->p == old(b->p); ensures b->r == old(b->r); ensures b->t == old(b->t); }
extern int32* id(int32* z) { ensures result == z; }
int32 f(struct o* b, struct o* e, int32* w, int32* y) { consumes h: held(b); owns *e; owns w[0..1]; owns y[0..1]; produces *b; requires b->t == y; requires b->r == w;  ensures 0 == 0; }
