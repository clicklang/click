struct vec { int *data; int len; int cap; };
void f(struct vec *n, struct vec *m, int *q, int *z) {
    int i = 0; while (i < 3) { int j = 0; while (j < 2) { n->len = j; j = j + 1; } if (i == 1) { { int *t = n->data; n->data = m->data; m->data = t; } } else { *q = 1; } i = i + 1; }
}
