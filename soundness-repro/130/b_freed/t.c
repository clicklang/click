#include <stdlib.h>
int f(void) { int *p = malloc(4); if (p == 0) return 1; free(p); return p != 0; }
