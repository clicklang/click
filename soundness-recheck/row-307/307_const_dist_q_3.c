unsigned char *back(unsigned char *u);
int f(int n) { unsigned char a[4]; a[0] = 1; unsigned char *q = back(a + 2); return q[3]; }
