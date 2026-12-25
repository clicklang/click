struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
void fill5(int *a, int n);
int f(int *o2) {
    int x1[2] = {2, 2};
    *(&x1[1]) = 2;
    fill5(x1, 1);
    int res = x1[1];
    return res;
}
