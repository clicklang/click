struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
void take2(int *a);
void give7(int *a);
void touch(int *a);
int f(int *o1) {
    take2(o1);
    give7(o1);
    *o1 = 2;
    touch(o1);
    int res = *o1;
    return res;
}
