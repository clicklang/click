#include <stdlib.h>
int eq(int *p, int *q) { return p == q; }
int f(void) { int *p = malloc(4); int *q; int r; if (!p) return 0; q = malloc(4); if (!q) { free(p); return 0; } r = eq(p, q); free(p); free(q); return r; }
