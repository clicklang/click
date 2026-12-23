#include <stdlib.h>
int f(unsigned char *p) { p[-2] = 5; p[-2] = 7; return p[-2]; }
int run(void) { unsigned char *b = calloc(4294967303ul, 1); if (!b) return 5; int r = f(b + 8); free(b); return r; }
