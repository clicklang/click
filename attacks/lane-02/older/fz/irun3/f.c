struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
void cp(int *a, int *b);
struct bx *mkba2(int *p);
void dropb(struct bx *p);
void freeb(struct bx *p);
struct h mkh(int *p) { struct h h; h.p = p; h.t = 1; return h; }
int *anyk7(void);
void drop(int *a);
int f(int *o1, struct u *a2, struct u *b3) {
    int x4 = 5;
    cp(&x4, &b3->w.i);
    int r5 = *(&a2->tag);
    struct bx *d6 = mkba2(&x4);
    struct h h7 = mkh(&d6->v);
    int *b8 = anyk7();
    int res = b3->w.i;
    freeb(d6);
    drop(b8);
    return res;
}
