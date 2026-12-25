struct h { int *p; int t; };
struct bx { int *p; int v; };
union w { int i; int *q; };
struct u { int tag; union w w; };
struct m { int a; int b; };
struct h mkh(int *p) { struct h h; h.p = p; h.t = 1; return h; }
int *anyk3(void);
int *idp(int *p);
void drop(int *a);
int f(int *o1) {
    int x2[3] = {3, 5, 3};
    int x3 = 1;
    *(&o1[1]) = 3;
    struct h h4; h4.p = &o1[0]; h4.t = 1;
    int *b5 = anyk3();
    int *i6 = idp(&x3);
    int res = *i6;
    drop(b5);
    return res;
}
