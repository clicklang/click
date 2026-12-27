struct vec { int *data; int len; };
void f(struct vec *n, int **b, int *z) { int *t; t = n->data; n->data = *b; *b = t; }
