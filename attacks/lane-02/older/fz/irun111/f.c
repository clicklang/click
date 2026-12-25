struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int *zero(void);
void cp(int *a, int *b);
int *any(void);
void fi(int *a);
void drop(int *a);
int f(int *o1, int i3, int *o5) {
    int x2[3] = {3, 7, 5};
    int x4 = 3;
    int *b6 = zero();
    int y7 = x2[i3] % 16;
    cp(b6, &x4);
    int *b8 = any();
    int res = x4;
    fi(b6);
    drop(b8);
    return res;
}
