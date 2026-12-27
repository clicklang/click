#include <stdlib.h>
struct box { unsigned long w; };
void set(struct box *b, int *n) { b->w = (unsigned long)n; }
int g(struct box *b, int *n) { unsigned long o = b->w; set(b, n); return b->w == o; }
