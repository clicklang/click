struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };

void touch5(int *a);
void touch(int *a);
void take7(int *a);
void give(int *a);
int f(int *o1, int i3, int i4, void (*cb2)(int *a)) {
    int x2[4] = {5, 2, 5, 3};
    int x5 = 1;
    cb2(&o1[3]);
    touch5(&x5);
    touch(&o1[3]);
    x5 = 2;
    take7(&x5);
    int res = o1[3];
    give(&x5);
    return res;
}
