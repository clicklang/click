#include <stdlib.h>
int rd(int *p, int *q) { return *q; }
int use(int *p) { int *q = malloc(4); if (q == 0) { return 0; } *p = 0; *q = 0; free(q); return rd(p, q); }
