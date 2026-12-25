struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int g1;
void touch1(int *a);
void touch7(int *a);
int f(void) {
    int *v2 = &g1;
    int i = 0; while (i < 2) { touch1(&g1); i = i + 1; }
    touch7(v2);
    int res = *(&g1);
    return res;
}
