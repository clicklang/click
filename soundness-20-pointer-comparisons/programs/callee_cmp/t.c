static int same(int *a, int *b) { return a == b; }
int f(int *p, int *q) { return same(p, q); }
