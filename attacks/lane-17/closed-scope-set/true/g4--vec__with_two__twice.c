struct vec { int *data; int len; int cap; };
void f(struct vec *n, int *q, int *z, int k) {
    *q = 1; n->data[0] = 4; *q = 1; *q = 1; n->data[0] = 4; *q = 1;
}
