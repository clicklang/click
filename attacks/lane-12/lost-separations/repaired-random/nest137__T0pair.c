struct vec { int *data; int len; int cap; };
void touch(int *x) { *x = 5; }
void f(struct vec *n, struct vec *m, int *q, int *z, int *c, int *d1, int *d2, int *w) {
    int t = 0;
    n->data = w;
    n->len = 0;
    t = 2;
    touch(q);
    m->data = d1;
    touch(q);
    m->len = 0;
}
