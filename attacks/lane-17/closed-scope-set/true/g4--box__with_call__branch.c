struct vec { int *data; int len; int cap; };
struct box { int tag; struct vec *v; };
void touch(int *x) { *x = 5; }
void f(struct box *n, int *q, int *z, int k) {
    if (k) { touch(q); }
}
