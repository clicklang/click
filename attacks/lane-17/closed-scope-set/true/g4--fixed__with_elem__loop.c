struct vec { int *data; int len; int cap; };
void f(struct vec *n, int *q, int *z, int k) {
    int i = 0; while (i < 3) { n->data[0] = 4; i = i + 1; }
}
