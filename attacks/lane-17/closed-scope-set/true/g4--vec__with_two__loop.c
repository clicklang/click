struct vec { int *data; int len; int cap; };
void f(struct vec *n, int *q, int *z, int k) {
    int i = 0; while (i < 3) { *q = 1; n->data[0] = 4; *q = 1; i = i + 1; }
}
