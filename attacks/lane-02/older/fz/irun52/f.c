struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };

int f(int *o1, int *o3, void (*cb1)(int *a)) {
    int x2 = 3;
    int *v4 = &o1[0];
    cb1(o3);
    int res = *v4;
    return res;
}
