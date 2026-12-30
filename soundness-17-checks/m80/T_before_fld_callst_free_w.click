verifying "T_before_fld_callst_free_w.c";
resource held(o: struct o*) { field q: int32*; owns *o; owns *(o->p); owns allocation(o->p, 4); fact o->p != 0; fact o->p == q; }
extern void del(struct o* b) { consumes h: held(b); produces *b; }
extern void tick(int32* z) { owns z[0..1]; }
int32 f(struct o* b, struct o* e, int32* w, struct o* c) { consumes h: held(b); produces *b; owns *e; requires h.q == w; ensures 0 == 0; }
