struct vec { int *data; int len; int cap; };
void f(struct vec *n, struct vec *m, int *q, int *z) {
    int k = 0; while (k < 3) { int i = 0; while (i < 2) { if (i == 1) { { int *t = n->data; n->data = m->data; m->data = t; } } else { *q = 1; } i = i + 1; } *q = k; k = k + 1; }
}
