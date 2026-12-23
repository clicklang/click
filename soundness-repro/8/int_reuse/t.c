#include <stdlib.h>
int f(void) { char *a = malloc(24); if (!a) return 1; unsigned long k = (unsigned long)a; free(a);
  char *b = malloc(24); if (!b) return 1; int d = k != (unsigned long)b; free(b); return d; }
