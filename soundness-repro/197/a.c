#include <stdlib.h>
void w(int *p) { *p = 9; }
int f(void) { int *p = malloc(4); if (p == 0) { return 0; } *p = 1;
  int *q = realloc(p, 8); w(p);
  if (q == 0) { free(p); return 1; }
  int r = *q; free(q); return r; }
