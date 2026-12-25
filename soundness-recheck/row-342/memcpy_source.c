unsigned char *back(unsigned char *b, unsigned char *u, int n) { return b; }
#include <string.h>
int f(int n) { unsigned char a[4]; a[0] = 1; unsigned char d[4]; unsigned char *q = back(a, a + n, n); memcpy(d, q, 4); return d[3]; }
