verifying "T_other_off_callst_may_r.c";
resource held(o: struct o*) { field q: int32*; owns *o; owns *(o->p); owns allocation(o->p, 4); fact o->p != 0; fact o->r == o->p + 1; }
extern void del(struct o* b) { owns h: held(b); }
extern void tick(int32* z) { owns z[0..1]; }
int32 f(struct o* b, struct o* e, int32* w, struct o* c) { owns h: held(b); owns g: held(c); owns *e;  ensures 0 == 0; } by { step(); step(); step(); step(); step(del, { h: g }); step_until(function.exit); close(); }
