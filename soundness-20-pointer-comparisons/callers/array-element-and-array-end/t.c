int eq(int *p, int *q) { return p == q; }
int f(int *a) { return eq(a + 1, a + 10); }
