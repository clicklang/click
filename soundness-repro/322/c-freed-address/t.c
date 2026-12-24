#include <stdlib.h>
void put(int *p); void take(int *p); void destroy(int *p) { take(p); free(p); }
int go(void) { int *p = malloc(4); if (p == 0) return 0; *p = 5; unsigned long n = (unsigned long)p; put(p); destroy(p); int *q = malloc(4); if (q == 0) return 0; int r = ((unsigned long)q == n); free(q); return r; }
