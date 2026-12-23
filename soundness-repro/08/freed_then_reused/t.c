#include <stdlib.h>
int f(void) { int *p = malloc(4); if (p == 0) return 0; unsigned long x = (unsigned long)p; free(p); int *q = malloc(4); if (q == 0) return 0; int r = x == (unsigned long)q; free(q); return r; }
