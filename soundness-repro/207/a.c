#include <stdlib.h>
int f(void) {
    char *p = malloc(16);
    if (p == 0) return 0;
    char *g = malloc(8);
    if (g == 0) { free(p); return 0; }
    char *q = realloc(p, 4096);
    char *m = malloc(8);
    int r = 0;
    if (m == p) r = 1;
    if (q == 0) { free(p); free(g); if (m != 0) free(m); return 0; }
    free(q);
    free(g);
    if (m == 0) return 0;
    free(m);
    return r;
}
