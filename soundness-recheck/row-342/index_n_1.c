unsigned char *back(unsigned char *b, unsigned char *u, int n) { return b; }
int f(int n) { unsigned char a[4]; a[n] = 1; unsigned char *q = back(a, a + n, n); return q[n + 1]; }
