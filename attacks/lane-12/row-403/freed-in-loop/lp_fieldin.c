#include <stdlib.h>
int f(int **a, int *q) { int n = 0; int d = 0; while (n < 2) { int *m = malloc(4); if (m != 0) { a[0] = m; free(m); } d = a[0] == q; n = n + 1; } return d; }
