struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int g3;
static void iset1(int *q, int v) { *q = v; }
static void iset2(int *p, int v) { iset1(p, v + 1); iset1(p, v); }
int f(int *o2) {
    int x1 = 7;
    int x4 = 1;
    iset2(&g3, 2);
    iset2(o2, 2);
    int res = x4;
    return res;
}
