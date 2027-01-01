#include <stdlib.h>
int f(void) { int *p = malloc(4); int *q = malloc(4); int r = 0; if (p && q) r = p == q; if (p) free(p); if (q) free(q); return r; }
