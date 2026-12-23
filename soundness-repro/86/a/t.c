#include <stdlib.h>
int g(int *old) {
  int *q = malloc(16);
  if (q == 0) return 0;
  int r = 0;
  if (old == q) r = 7;
  free(q);
  return r;
}
int argfreed(void) { int *p = malloc(16); if (p == 0) return 0; free(p); return g(p); }
