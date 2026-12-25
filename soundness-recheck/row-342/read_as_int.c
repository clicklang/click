unsigned char *back(unsigned char *b, unsigned char *u, int n) { return b; }
#include <string.h>
int f(int n) { unsigned char a[4]; a[0] = 1; unsigned char *q = back(a, a + n, n); unsigned v; memcpy(&v, q, 4); return v == v; }
