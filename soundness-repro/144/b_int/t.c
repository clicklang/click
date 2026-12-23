#include <stdlib.h>
int f(void) { unsigned char *c = malloc(8); if (!c) return 5; void *v = c + 1; int *q = v; *q = 5; int r = *q; free(c); return r; }
