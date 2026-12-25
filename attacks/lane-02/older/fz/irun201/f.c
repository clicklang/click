struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
int *idp(int *p);
int f(struct u *a1, struct u *b2) {
    int *i3 = idp(&a1->w.i);
    int y4 = (unsigned)b2->tag < 3u;
    *(&b2->tag) = 5;
    int res = *(&a1->tag);
    return res;
}
