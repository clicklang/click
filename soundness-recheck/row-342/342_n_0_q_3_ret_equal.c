unsigned char *back(unsigned char *u, int n);
int f(int n) { unsigned char a[4]; a[0] = 1; unsigned char *q = back(a + n, n); return q[3]; }
