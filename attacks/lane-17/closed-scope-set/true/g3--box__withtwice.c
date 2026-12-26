struct vec { int *data; int len; int cap; };
struct box { int tag; struct vec *v; };
void f(struct box *n, int *q, int *z, int k) {
    *q = 1;
    *q = 2;
    *q = 3;
}
