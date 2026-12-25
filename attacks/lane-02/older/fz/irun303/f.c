struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
void touch(int *a);
struct h mkh(int *p) { struct h h; h.p = p; h.t = 1; return h; }
int f(int *o2) {
    int x1 = 5;
    int *v3 = x1 < 0 ? o2 : o2;
    *o2 = x1;
    touch(o2);
    struct h h4 = mkh(o2);
    int y5 = (unsigned char)(x1 + 7);
    int res = x1;
    return res;
}
