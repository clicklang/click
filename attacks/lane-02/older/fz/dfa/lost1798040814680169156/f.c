struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
void touch2(int *a);
struct bx *mkb3(int *p);
void dropb(struct bx *p);
void freeb(struct bx *p);
int f(int *o2) {
    int x1 = 5;
    touch2(&x1);
    struct bx *d3 = mkb3(&x1);
    *(&d3->v) = 7;
    int res = x1;
    dropb(d3);
    return res;
}
