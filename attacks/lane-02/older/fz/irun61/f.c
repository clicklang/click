struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int g5;
static int *iid(int *p) { return p; }
static void iadd(int *p, int v) { int t = *p; if (t < 1000) { *p = v; } else { *p = v; } }
struct h mkh(int *p) { struct h h; h.p = p; h.t = 1; return h; }
void hgg5(void);
int *idp(int *p);
int f(int *o1, int i3, int *o4) {
    int x2[3] = {3, 5, 2};
    int *v6 = iid(&x2[i3]);
    iadd(&x2[i3], 5);
    struct h h7 = mkh(o4);
    struct h h8 = h7;
    hgg5();
    int *i9 = idp(&g5);
    int res = o1[i3];
    return res;
}
