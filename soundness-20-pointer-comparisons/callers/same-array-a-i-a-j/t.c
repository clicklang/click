int eq(int *p, int *q) { return p == q; }
int f(int *a, int i, int j) { return eq(a + i, a + j); }
