#include <stdlib.h>
int f(int **a, int *q) { int *z = 0; int *m = malloc(4); if (m != 0) { z = m; free(m); } a[0] = z; return 0; }
