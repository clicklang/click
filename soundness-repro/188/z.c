struct P { int u; int v; };
struct P *mp(void); int *mk(void); void fi(int *a); void fp(struct P *p);
void cp(int *a, int *b) { *a = *b; }
int t(void) { int *b = mk(); struct P *q = mp(); cp(b, &q->v); int r = *b; fp(q); fi(b); return r; }
