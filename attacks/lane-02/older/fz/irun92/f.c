struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
void fill3(int *a, int n);
int f(int *o1, int i3) {
    int x2[4] = {7, 2, 5, 2};
    int x4 = 5;
    fill3(o1 + 1, 2);
    int y5 = i3 == o1[3 - i3];
    int res = o1[3 - i3];
    return res;
}
