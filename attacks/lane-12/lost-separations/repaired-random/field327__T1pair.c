struct vec { int *data; int len; int cap; };
void touch(int *x) { *x = 5; }
void f(struct vec *n, struct vec *m, int *q, int *z, int *c, int *d1, int *d2, int *w) {
    int t = 0;
    m->data[0] = 4;
    n->data = w;
    touch(q);
    touch(q);
}
