struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int g2;
void take2(int *a);
void give(int *a);
int f(int *o1) {
    int *v3 = g2 < 2 ? &g2 : &g2;
    take2(v3);
    int *v4 = g2 < 5 ? o1 : v3;
    int res = *o1;
    give(v3);
    return res;
}
