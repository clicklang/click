struct T { int c; int d; };
struct S { int a; int b[2]; struct T n; int *q; };
int G0;
int G1;
int g(int *u, int k) {
    *u = 2;
    return 3;
}
int f(struct S *s) {
    int x = 3;
    struct S v;
    v.a = 7;
    v.b[0] = 0;
    v.b[1] = 1;
    v.n.c = 7;
    v.n.d = 0;
    v.q = &x;
    x = 3;
    int r1 = g(&v.n.c, 7);
    x = 3;
    int r2 = g(&v.n.d, 0);
    return v.n.d;
}
