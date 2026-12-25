struct bx { int *p; int v; };
void s2(int *a); void s7(int *a); struct bx *mk(int *p); struct bx *nw(void); void st(int *a);
int f(int *o) { int x = 5; s2(&x); struct bx *d = nw(); d->v = 7; return x; }