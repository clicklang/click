unsigned char *back(unsigned char *b, unsigned char *u, int n) { return b; }
int f(int n, int i) { unsigned char a[4]; a[0] = 1; unsigned char *q = back(a, a + n, n); q[i] = 5; return q[i]; }
