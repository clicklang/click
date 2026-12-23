#include <stdlib.h>
int f(void) { int *p = malloc(16); if (p == 0) return 0; int *q = malloc(16); if (q == 0) { free(p); return 0; } int r = 0; if (p == q) r = 7; free(q); free(p); return r; }
