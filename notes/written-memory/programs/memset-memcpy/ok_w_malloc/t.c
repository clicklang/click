#include <stdlib.h>
#include <string.h>
void f(int *o) { int *m = malloc(8); if (m == 0) { memset(o, 0, 8); return; } m[0] = 1; m[1] = 2; memcpy(o, m, 8); free(m); }
