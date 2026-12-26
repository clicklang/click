struct vec { int *data; int len; int cap; };
void f(struct vec *n, struct vec *m, int *q, int *z) {
    { int u = 3; *q = 1; n->len = 1; m->len = 2; } n->len = 5; 
}
