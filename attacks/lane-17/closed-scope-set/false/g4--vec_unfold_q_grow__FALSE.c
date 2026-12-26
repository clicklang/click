struct vec { int *data; int len; int cap; };
void f(struct vec *n, int *q, int *z, int *m, int *d) {
    *q = 1; n->cap = n->cap + 1;
}
