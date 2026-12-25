unsigned char *back(unsigned char *b, unsigned char *u, unsigned char n) { return b; }
int f(unsigned char n) { unsigned char a[4]; a[0] = 1; unsigned char *q = back(a, a + n, n); return q[3]; }
