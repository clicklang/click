struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int *idp(int *p);
int f(void) {
    int x1 = 3;
    int *i2 = idp(&x1);
    int res = *i2;
    return res;
}
