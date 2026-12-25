struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
void touch3(int *a);

int f(int *o3, void (*cb2)(int *a)) {
    int x1[4] = {3, 5, 7, 7};
    int x2 = 7;
    int r4 = *(&x1[3]);
    if (x2 != 3) { *(&x1[1]) = 7; }
    touch3(o3);
    int y5 = x2 - x1[1];
    int y6 = y5 | 2;
    cb2(&x1[1]);
    int res = r4;
    return res;
}
