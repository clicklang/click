unsigned char *back(unsigned char *b, unsigned char *u, int n) { return b; }
int f(int n, int c) { unsigned char a[4]; if (c) { a[3] = 1; } else { a[3] = 2; } unsigned char *q = back(a, a + n, n); return q[3]; }
