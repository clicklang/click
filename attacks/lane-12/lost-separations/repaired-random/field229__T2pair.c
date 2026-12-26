struct vec { int *data; int len; int cap; };
void touch(int *x) { *x = 5; }
void f(struct vec *n, struct vec *m, int *q, int *z, int *c, int *d1, int *d2, int *w) {
    int t = 0;
    n->data = d2;
    m->data = d1;
    n->data = d1;
    m->data = d2;
    t = 2;
    n->data = w;
    n->len = 0;
}
