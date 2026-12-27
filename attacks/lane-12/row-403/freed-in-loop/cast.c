#include <stdlib.h>
void use(int *p);
int f(int **a, int *q) { int *z = 0; int d = 0; int n = 0; while (n < 2) { int *m = malloc(4); if (m != 0) { z = m; free(m); } n = n + 1; } unsigned long u = (unsigned long)z; return u == 5; }
