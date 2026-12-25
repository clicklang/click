unsigned char *back(unsigned char *b, unsigned char *u, int n) { return b; }
int f(int n) { unsigned char a[4]; a[0] = 1; unsigned char *u = a + n; unsigned char *q = back(a, u, n); return q[3]; }
