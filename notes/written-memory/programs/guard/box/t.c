#include <stdlib.h>
int *mk(void) { int *q = malloc(4); if (!q) return 0; return q; }
int g(int *q) { if (!q) return 0; int r = *q; free(q); return r; }
int top(void) { return g(mk()); }
