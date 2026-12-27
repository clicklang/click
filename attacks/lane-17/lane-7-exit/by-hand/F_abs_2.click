verifying "F_abs_2.c";
resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
abstract resource tok(p: struct s*);
extern void put(struct s* p, int32* b) { consumes b[0..4]; produces tok(p); }
extern void part(struct s* p, int32* b) { owns b[0..4]; produces tok(p); }
void f(struct s* p, int32* a, int32* b) { consumes b[0..4]; consumes a[0..4]; produces tok(p); ensures separate(tok(p), memory(b[0..4])); } by { step(put); step_until(function.exit); close(); }
