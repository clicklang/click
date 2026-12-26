struct vec { int *data; int len; int cap; };
struct box { int tag; struct vec *v; };
void f(struct box *n, struct box *m, int *q) {
    *q = 1;
    *q = 2;
}
