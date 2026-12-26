struct vec { int *data; int len; int cap; };
void f(struct vec *n, int *q, int *z) { n->data[0] = 3; }
void g(struct vec *n, int *q, int *z) { n->len = 3; }
void h(struct vec *n, int *q, int *z) { *q = 3; }
