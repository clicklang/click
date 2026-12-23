static int *g(void) { int v = 3; return &v; }
struct t { int *p; };
int cq(struct t *s) { return s->p != 0; }
int f(void) { struct t s; int *p = g(); s.p = p; return cq(&s); }
