struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
void touch(int *a);
int look(int *a);
struct h mkh(int *p) { struct h h; h.p = p; h.t = 1; return h; }
int f(void) {
    int x1 = 1;
    int *v2 = &x1;
    int y3 = x1 & 7;
    int i = 0; while (i < 1) { touch(v2); i = i + 1; }
    int r4 = look(&x1);
    struct h h5 = mkh(&x1);
    int res = *h5.p;
    return res;
}
