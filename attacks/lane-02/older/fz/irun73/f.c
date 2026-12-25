struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int g4;
int look(int *a);
int f(int *o1, int i2, int *o3) {
    int y5 = o1[i2] < i2;
    int r6 = look(o3);
    int *v7 = y5 < 0 ? &o1[0] : o3;
    int res = r6;
    return res;
}
