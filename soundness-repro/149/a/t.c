#include <stdint.h>
int f(void) { int m[4]; long *a = (long *)(void *)m; long *b = (long *)(void *)(m + 1);
  long d = (long)((uintptr_t)a - (uintptr_t)b); long e = d / 8; long g = a - b; return g == e; }
