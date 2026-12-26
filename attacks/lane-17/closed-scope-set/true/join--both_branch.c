struct vec { int *data; int len; int cap; };
void f(struct vec *n, int *q, int *z) { if (*q > 0) { n->len = 1; } else { n->len = 2; } }
