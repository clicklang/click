unsigned char *back(unsigned char *b, unsigned char *u, int n) { return b; }
int g(unsigned char *p) { return p[0]; }
int f(int n) { unsigned char a[4]; a[0] = 1; unsigned char *q = back(a, a + n, n); return g(q + 3); }
