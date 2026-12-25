struct T { int c; int d; };
struct S { int a; int b[2]; struct T n; int *q; };
int G0;
int G1;
int g(struct S *u, int *v, int k) {
    G1 = 2;
    G1 = 1;
    return u->b[1];
}
int f(int *p, int *q, struct S *s, int k2) {
    int x = 7;
    int y = 1;
    int r1 = g(s, &s->b[0], 7);
    G1 = s->a;
    s->b[0] = 7;
    return s->n.d;
}
