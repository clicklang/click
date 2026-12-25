struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int *mk(void);

void fi(int *a);
int f(int *o2, void (*cb2)(int *a)) {
    int x1 = 3;
    int *b3 = mk();
    cb2(o2);
    int res = *b3;
    fi(b3);
    return res;
}
