struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int g4;
int *pick(int *p, int *q);
int f(struct u *a2, struct u *b3) {
    int x1 = 5;
    int x5 = 7;
    int *i6 = pick(&x5, &b3->w.i);
    int *v7 = i6;
    *a2 = *b3;
    int res = a2->w.i;
    return res;
}
