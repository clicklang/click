#include <stdlib.h>
int *mk(void) { int *n = malloc(4); if (n == 0) abort(); *n = 1; return n; }
void dr(int *n) { free(n); }
int same(int **a, int *q, int k) {
    int *m = malloc(4);
    if (m == 0) { return 0; }
    int *z = a[0];
    a[0] = m;
    int d = a[k] == q;
    a[0] = z;
    free(m);
    return d;
}
int loop(int *q) {
    int *z = 0; int n = 0;
    while (n < 2) { int *m = malloc(4); if (m != 0) { z = m; free(m); } n = n + 1; }
    return z == q;
}
#include <stdio.h>
int main(void) { int *a[4] = {0}; int *o = malloc(4); printf("%p\n", (void*)o); free(o); printf("same: %d  loop: %d\n", same(a, o, 0), loop(o)); }
