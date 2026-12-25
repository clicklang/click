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
extern struct out *mo(struct bx *d) { produces *result; ensures aligned(result, 8); ensures result->in == d; }
int f(int n, int **o) { owns *o; ensures result == 7; }
