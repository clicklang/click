struct vec { int *data; int len; int cap; };
void f(struct vec *n, int *q, int *z, int k) {
    n->data[0] = 4; n->data = n->data; n->data[0] = 4; n->data = n->data;
}
