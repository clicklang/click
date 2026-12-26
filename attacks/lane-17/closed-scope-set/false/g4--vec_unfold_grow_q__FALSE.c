struct vec { int *data; int len; int cap; };
void f(struct vec *n, int *q, int *z, int *m, int *d) {
    n->cap = n->cap + 1; *q = 1;
}
