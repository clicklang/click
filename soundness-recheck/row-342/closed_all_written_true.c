unsigned char *back(unsigned char *b, unsigned char *u, int n) { return b; }
int f(int n) { unsigned char a[4]; a[0] = 1; a[1] = 2; a[2] = 3; a[3] = 4; unsigned char *q = back(a, a + n, n); return q[3]; }
