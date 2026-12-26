struct vec { int *data; int len; int cap; };
void swp(struct vec *n, struct vec *m) { int *t = n->data; n->data = m->data; m->data = t; }
void f(struct vec *n, struct vec *m, int *q, int *z) {
    int k = 0; while (k < 3) { int i = 0; while (i < 2) { n->len = 1; swp(n, m); n->len = 2; i = i + 1; } *q = k; k = k + 1; }
}
