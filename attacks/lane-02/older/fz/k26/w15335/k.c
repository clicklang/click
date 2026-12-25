struct bx { int *p; int v; };
int *gp; struct bx gb; struct bx *gd;
void s2(int *a); void s7(int *a); void s5(int *a); void any(void);
struct bx *mk(int *p); struct bx *nw(void); struct bx *wrap(int *p); void unwrap(struct bx *d); void wo(struct bx *d); void w5(struct bx *d); void wl(struct bx *d); void ws(struct bx *d);
void wg(void); void wgb(void); void wgd(void); void sg(int *p); void tk(int *p); int *bk(void); void setp(int **a, int *p); void w2(int *a, struct bx *d); void ww(int **pp);
static void i5(struct bx *d) { *(d->p) = 5; } static void iv(struct bx *d) { d->v = 5; } static void ig(void) { *gp = 5; }
void tk2(int *p); void tb2(struct bx *d); void tv2(struct bx *d); void tr2(int *a, int n); void tkk(int *p); int *gx(int *p);void give(int *a); void giv5(int *a); int *swp(int *a, int *b); int *hb(int *a); struct bx *mv(struct bx *d); void gb2(struct bx *d); void ghalf(struct bx *d); void th(struct bx *d); void tv(struct bx *d); void gv(struct bx *d); void ret(int **a); void gr(int *a, int n); void tr(int *a, int n); void cond(int *a, int n); void tb(struct bx *d); struct bx *wb(struct bx *d); int *keep(int *a, int *b);
int f(int n, int *o) { int x = 0; s2(&x); tk(&x); give(&x); int y = x; tk(&x); give(&x); return x == y; }