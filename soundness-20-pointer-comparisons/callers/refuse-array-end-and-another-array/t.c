int eq(int *p, int *q) { return p == q; }
int f(int *a, int *b) { return eq(a + 4, b); }
