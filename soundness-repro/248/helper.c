struct bx { int *p; int v; };
struct bx *mk(int *p); void set2(int *a); void set5(int *a);
static void wrap(int *a) { set5(a); }
int f(void) { int x = 0; set2(&x); struct bx *d = mk(&x); wrap(d->p); return x; }
