struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
static void iset(int *p, int v) { *p = v; }
int f(int *o1, int *o3) {
    int x2 = 1;
    iset(o3, 3);
    if (o1[0] >= 2) { *(&x2) = 3; }
    int res = o1[0];
    return res;
}
