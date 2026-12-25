unsigned char *back(unsigned char *b, unsigned char *u, int n) { return b; }
int f(int n, int m) { unsigned char a[4]; a[0] = 1; unsigned char *q = back(a, a + n, n); return q[m]; }
