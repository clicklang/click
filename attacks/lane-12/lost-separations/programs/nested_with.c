struct vec { int *data; int len; int cap; };
struct box { int tag; struct vec *v; };
void f(struct box *b, int *q) { b->v->data[0] = 1; b->tag = 2; *q = 3; }
