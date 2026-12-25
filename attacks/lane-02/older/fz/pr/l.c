struct bx { int *p; int v; };
int g3;
struct bx *mk(int *p); int *nk(void); struct bx *nw(void); void inc(void);
int f(int *o) { struct bx *d = mk(o); *d->p = 5; int *b = nk(); return *o; }