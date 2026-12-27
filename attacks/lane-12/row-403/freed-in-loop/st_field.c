#include <stdlib.h>
int f(int **a, int *q) { int *m = malloc(4); if (m != 0) { a[0] = m; free(m); } return a[0] == q; }
