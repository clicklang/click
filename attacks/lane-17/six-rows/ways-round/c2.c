struct vec { int *data; int len; };
void f(struct vec *n, int **b, int *z);
void top(struct vec *n, int **b, int *z) { f(n, b, z); }
