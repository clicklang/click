struct bx { int *p; int v; };
int *gp; struct bx gb; struct bx *gd;
void s2(int *a); void s7(int *a); void s5(int *a); void any(void);
struct bx *mk(int *p); struct bx *nw(void); struct bx *wrap(int *p); void unwrap(struct bx *d); void wo(struct bx *d); void w5(struct bx *d); void wl(struct bx *d); void ws(struct bx *d);
void wg(void); void wgb(void); void wgd(void); void sg(int *p); void tk(int *p); int *bk(void); void setp(int **a, int *p); void w2(int *a, struct bx *d); void ww(int **pp);
static void i5(struct bx *d) { *(d->p) = 5; } static void iv(struct bx *d) { d->v = 5; } static void ig(void) { *gp = 5; }
void sreg(int *p); void preg(void); void ureg(void); int *lend(int *p); void back(int *p); void ph(int *p); void sw(int **a, int **b); void st2(struct bx *d, int *q); struct bx *two(int *p, int *q); void either(struct bx *d, struct bx *e); void fr(struct bx *d);
int f(int n, int **o) { int x = 0; s2(&x); s7(&x); struct bx *d = nw(); s5(&x); for (int i = 0; i < 2; i++) { d->v = i; } return x; }