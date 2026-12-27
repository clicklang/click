verifying "F_given_away_2.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
extern void give(int32* b) { consumes b[0..4]; }
extern void mk(struct s* p) { consumes *p; produces buf(p); }
void f(struct s* p, int32* a, int32* b, int32 i, int32 n) { consumes *p; consumes b[0..4]; consumes a[0..4]; produces buf(p); ensures separate(buf(p), memory(b[0..4])); } by { step(give); step(mk); step_until(function.exit); close(); }
