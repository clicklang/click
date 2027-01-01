#include <stdlib.h>
int f(int *q) { int *p = malloc(4); int r; if (!p) return 0; r = p == q; free(p); return r; }
