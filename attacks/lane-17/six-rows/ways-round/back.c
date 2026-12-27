struct vec { int len; int *data; };
void f(struct vec *n, int *q, int *z) { int *o = n->data; n->data = q; n->data = o; }
