struct vec { int *data; int len; int cap; };
struct box { int tag; struct vec *v; };
void f(struct box *n, int *q, int *z, int k) {
    n->v = n->v; n->v = n->v;
}
