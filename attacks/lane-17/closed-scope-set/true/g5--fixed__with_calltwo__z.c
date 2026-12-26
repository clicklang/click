struct vec { int *data; int len; int cap; };
void touch(int *x) { *x = 5; }
void setlen(struct vec *v) { v->len = 0; }
void f(struct vec *n, int *q, int *z, int k, int *w, int *d) {
    touch(q); setlen(n); touch(q);
}
