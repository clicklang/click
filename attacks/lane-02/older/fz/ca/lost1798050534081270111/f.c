struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int g5;
static int iget(int *p) { return *p; }
void take7(int *a);
void give3(int *a);
int f(int *o1, int i3) {
    int x2[2] = {1, 1};
    int x4 = 7;
    int y6 = iget(&x4);
    take7(&o1[1]);
    give3(&o1[1]);
    x4 = 3;
    int y7 = o1[2] & 2;
    int res = y7;
    return res;
}
