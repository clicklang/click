#include <stdlib.h>
void g(unsigned char *p) { p[0] = 7; }
int f(unsigned char *p) { p[0] = 5; g(p); return p[0]; }
int run(void) { unsigned char *b = calloc(1073741840, 1); if (!b) return 5; int r = f(b + 1073741824); free(b); return r; }
