struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int g3;
struct bx *mkb(int *p);
void dropb(struct bx *p);
void freeb(struct bx *p);
void incg3(void);
int f(void) {
    int x1[2] = {5, 5};
    int x2 = 3;
    int x4 = 7;
    x4 = 5;
    struct bx *d5 = mkb(&x2);
    incg3();
    int res = g3;
    dropb(d5);
    return res;
}
