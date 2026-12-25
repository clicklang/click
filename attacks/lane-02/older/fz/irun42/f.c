struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
struct h mkh(int *p) { struct h h; h.p = p; h.t = 1; return h; }
void touch(int *a);
int f(int *o2) {
    int x1 = 1;
    int x3 = 2;
    struct h h4 = mkh(&x3);
    touch(h4.p);
    *o2 = 5;
    *(&x3) = x3;
    int res = x1;
    return res;
}
