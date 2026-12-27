#include <stdlib.h>
struct box { int *p; int v; };
void renew(struct box *b);
int f(struct box *b, struct box *c, int **a, int *q, int k) { renew(b); int i = 0; int *z = a[0]; while (i < 3) { z = a[i]; i = i + 1; } return z == q; }
