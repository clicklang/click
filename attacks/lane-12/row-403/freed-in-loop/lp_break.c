#include <stdlib.h>
int f(int **a, int *q) { int *z = 0; int n = 0; while (n < 2) { int *m = malloc(4); if (m != 0) { z = m; free(m); break; } n = n + 1; } return z == q; }
