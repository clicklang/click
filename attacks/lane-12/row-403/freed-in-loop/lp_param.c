#include <stdlib.h>
int f(int **a, int *q) { int n = 0; int *m = 0; while (n < 2) { m = malloc(4); if (m != 0) { free(m); } n = n + 1; } return m == q; }
