struct bx { int *p; int v; };
int *gp; struct bx gb; struct bx *gd;
void s2(int *a); void s7(int *a); void s5(int *a); void any(void);
struct bx *mk(int *p); struct bx *nw(void); struct bx *wrap(int *p); void unwrap(struct bx *d); void wo(struct bx *d); void w5(struct bx *d); void wl(struct bx *d); void ws(struct bx *d);
void wg(void); void wgb(void); void wgd(void); void sg(int *p); void tk(int *p); int *bk(void); void setp(int **a, int *p); void w2(int *a, struct bx *d); void ww(int **pp);
static void i5(struct bx *d) { *(d->p) = 5; } static void iv(struct bx *d) { d->v = 5; } static void ig(void) { *gp = 5; }
static void n5(int *a) { s5(a); }
static void n5d(struct bx *d) { s5(d->p); }
static void two(struct bx *d) { s7(d->p); s5(d->p); }
static void cnd(struct bx *d, int n) { if (n) s5(d->p); else s7(d->p); }
struct out { struct bx *in; }; struct out *mo(struct bx *d);
static void deep(struct out *o) { s5(o->in->p); }
static void lp(struct bx *d) { for (int i = 0; i < 2; i++) s5(d->p); }
int f(int n, int **o) { int x = 0; s2(&x); *o = &x; n5(*o); return x; }