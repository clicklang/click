#include <stdlib.h>
int f(int **a, int *q) { int *z = a[1]; int n = 0; while (n < 1) { free(z); n = n + 1; } return z == q; }
