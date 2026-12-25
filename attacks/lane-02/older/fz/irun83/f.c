struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int g4;
struct bx *mkba(int *p);
void dropb(struct bx *p);
void freeb(struct bx *p);
void seth(struct h *a, int *v);
int f(int *o1, int i2, int *o3) {
    struct bx *d5 = mkba(&o1[1]);
    int r6 = *(&o1[i2]);
    struct h h7; h7.p = &d5->v; h7.t = 1;
    seth(&h7, d5->p);
    int res = o1[i2];
    freeb(d5);
    return res;
}
