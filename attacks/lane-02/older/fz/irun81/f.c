struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int g5;
struct h mkh(int *p) { struct h h; h.p = p; h.t = 1; return h; }
int f(int i2, int *o4) {
    int x1[4] = {1, 1, 3, 3};
    int x3 = 7;
    *o4 = g5;
    int y6 = x3 < 2;
    struct h h7 = mkh(&g5);
    int res = y6;
    return res;
}
