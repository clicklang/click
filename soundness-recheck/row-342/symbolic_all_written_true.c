unsigned char *back(unsigned char *b, unsigned char *u, int n) { return b; }
int f(int n, int i) { unsigned char a[4]; a[0] = 1; a[1] = 1; a[2] = 1; a[3] = 1; unsigned char *q = back(a, a + n, n); return q[i]; }
