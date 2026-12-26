struct vec { int *data; int len; int cap; };
struct box { int tag; struct vec *v; };
void f(struct box *n, int *q, int *z, int k) {
    int i = 0; while (i < 3) { *q = 1; n->tag = 4; *q = 1; i = i + 1; }
}
