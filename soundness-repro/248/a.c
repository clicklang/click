struct bx { int *p; int v; };
struct bx *mk(int *p); void set7(int *a); void set5(int *a);
int f(void) { int x = 2; struct bx *d = mk(&x); set7(d->p); set5(d->p); return x; }
