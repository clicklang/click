struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
void cp(int *a, int *b);
struct h mkh(int *p) { struct h h; h.p = p; h.t = 1; return h; }
void fill2(int *a, int n);
int f(int i2, int i3) {
    int x1[4] = {1, 3, 7, 2};
    int x4 = 1;
    cp(&x1[0], &x4);
    int r5 = *(&x1[0]);
    struct h h6; h6.p = &x1[0]; h6.t = 2;
    fill2(x1 + 2, 1);
    int res = *(&x4);
    return res;
}
