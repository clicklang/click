#include <stdlib.h>
int run(int **z, int *y) { int i = 0; while (i < 1) { *z = y; i = i + 1; } free(y); return **z; }
