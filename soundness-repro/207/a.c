#include <stdlib.h>
int f(void) {
    char *p = malloc(16);
    if (p == 0) return 0;
    char *g = malloc(8);
    if (g == 0) { free(p); return 0; }
    char *q = realloc(p, 4096);
    char *m = malloc(8);
    if (m == 0) { free(g); if (q == 0) { free(p); return 0; } free(q); return 0; }
    int r = 0;
    if (m == p) r = 1;
    if (q == 0) { free(p); free(g); free(m); return 0; }
    free(q);
    free(g);
    free(m);
    return r;
}
