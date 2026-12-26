struct vec { int *data; int len; int cap; };
void f(struct vec *n, int *q, int *z, int k) {
    if (k) { n->data[0] = 4; n->data = n->data; }
}
