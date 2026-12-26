struct vec { int *data; int len; int cap; };
void f(struct vec *n, int *q, int *z, int k, int *w, int *d) {
    n->data[k] = n->data[n->len - 1]; n->len = n->len - 1; *q = k;
}
