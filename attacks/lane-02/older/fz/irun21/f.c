struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
void touch(int *a);
int f(int *o1, struct u *a2, struct u *b3) {
    *(&b3->tag) = 3;
    touch(&a2->tag);
    int res = a2->w.i;
    return res;
}
