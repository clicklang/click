struct vec { int *data; int len; int cap; };
void touch(int *x) { *x = 5; }
void f(struct vec *n, int *q, int *z, int k) {
    touch(q); touch(q);
}
