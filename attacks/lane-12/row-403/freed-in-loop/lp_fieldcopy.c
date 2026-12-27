#include <stdlib.h>
int f(int **a, int *q) { int n = 0; while (n < 2) { int *m = malloc(4); if (m != 0) { a[0] = m; free(m); } n = n + 1; } int *y = a[0]; return y == 0; }
