#include <stdlib.h>
int rd(int *b, int n) { return n; }
int f(void) { int *q = malloc(8000000000ul); if (q == 0) { return 0; } int r = rd(q, 2000000000); free(q); return r == 2000000000; }
