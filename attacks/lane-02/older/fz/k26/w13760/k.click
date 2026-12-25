verifying "k.c";
resource box(d: struct bx*) { owns *d; owns *(d->p); }
resource boxv(d: struct bx*, k: int32) { owns *d; owns *(d->p); fact *(d->p) == k; }
resource held(p: int32*) { owns *p; }
extern void s2(int *a) { owns *a; ensures *a == 2; }
extern void s7(int *a) { owns *a; ensures *a == 7; }
extern void s5(int *a) { owns *a; ensures *a == 5; }
extern void any() { ensures 0 == 0; }
extern struct bx *mk(int *p) { produces *result; ensures aligned(result, 8); ensures result->p == p; }
extern struct bx *nw() { produces *result; ensures aligned(result, 8); }
extern void setp(int **a, int *p) { owns *a; ensures *a == p; }
extern struct bx *wrap(int *p) { consumes *p; produces box(result); ensures aligned(result, 8); ensures result->p == p; }
extern void unwrap(struct bx *d) { consumes box(d); produces *d; produces *(d->p); ensures d->p == old(d->p); ensures *(d->p) == old(*(d->p)); }
extern void wo(struct bx *d) { owns *d; owns *(d->p); ensures d->p == old(d->p); ensures *(d->p) == 5; }
extern void w5(struct bx *d) { views d->p; owns *(d->p); ensures *(d->p) == 5; }
extern void wl(struct bx *d) { owns box(d); ensures d->p == old(d->p); ensures *(d->p) == 5; }
extern void ws(struct bx *d) { owns d->v; ensures d->v == 5; }
extern void wg() { views gp; owns *gp; ensures *gp == 5; }
extern void wgb() { views gb.p; owns *(gb.p); ensures *(gb.p) == 5; }
extern void sg(int *p) { owns gp; ensures gp == p; }
extern void ww(int **pp) { views *pp; owns **pp; ensures **pp == 5; }
extern void w2(int *a, struct bx *d) { owns *a; owns *(d->p); views d->p; ensures *(d->p) == 5; ensures *a == 9; }
extern void tk(int *p) { consumes *p; }
extern int *bk() { produces *result; ensures aligned(result, 4); }
extern void tk2(int *p) { consumes *p; ensures *p == 2; }
extern void tb2(struct bx *d) { consumes *d; ensures d->v == 2; }
extern void tv2(struct bx *d) { consumes d->v; ensures d->v == 2; }
extern void tr2(int *a, int n) { requires 0 <= n; consumes a[0..n]; ensures a[0] == 2; }
extern void tkk(int *p) { consumes *p; ensures *p == old(*p); }
extern int *gx(int *p) { produces *result; ensures result == p; }
extern void give(int *a) { produces *a; }
extern void giv5(int *a) { produces *a; ensures *a == 5; }
extern int *swp(int *a, int *b) { consumes *a; produces *result; ensures result == a; owns *b; ensures *b == old(*b); }
extern int *hb(int *a) { consumes *a; produces *result; ensures result == a; ensures *result == 7; }
extern struct bx *mv(struct bx *d) { consumes *d; produces *result; ensures aligned(result, 8); ensures result->p == old(d->p); }
extern void tb(struct bx *d) { consumes *d; }
extern void gb2(struct bx *d) { produces *d; }
extern void tv(struct bx *d) { consumes d->v; }
extern void gv(struct bx *d) { produces d->v; }
extern void tr(int *a, int n) { requires 0 <= n; consumes a[0..n]; }
extern void gr(int *a, int n) { requires 0 <= n; produces a[0..n]; }
extern struct bx *wb(struct bx *d) { consumes *d; produces *result; ensures result == d; ensures result->p == old(d->p); }
extern int *keep(int *a, int *b) { owns *a; ensures *a == old(*a); consumes *b; produces *result; ensures result == b; }
int f(int n, int *o) {  ensures result == 7; }
