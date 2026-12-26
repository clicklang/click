struct vec { int *data; int len; int cap; };
void f(struct vec *n, int *q, int *z) {
    n->cap = 3;
    *q = 1;
}
