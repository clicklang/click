struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int *idp(int *p);
int f(int *o1, int i2) {
    int *i3 = idp(&o1[i2]);
    if (o1[2] == 3) { *(&o1[2]) = 3; }
    int res = i2;
    return res;
}
