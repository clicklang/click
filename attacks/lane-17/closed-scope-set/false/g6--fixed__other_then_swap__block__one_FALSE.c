struct vec { int *data; int len; int cap; };
void f(struct vec *n, struct vec *m, int *q, int *z) {
    { int u = 3; m->len = 1; { int *t = n->data; n->data = m->data; m->data = t; } } n->len = 5; 
}
