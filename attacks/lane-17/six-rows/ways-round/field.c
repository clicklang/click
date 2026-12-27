struct vec { int len; int *data; };
void f(struct vec *n, int *q, int *z) { if (*q > 0) { n->len = 1; } else { n->len = 2; } }
