int *back(int *b, int *u, int n) { return b; }
int f(int n) { int a[4]; a[0] = 1; int *q = back(a, a + n, n); return q[3]; }
